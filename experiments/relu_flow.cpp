// Adapted from grouped_solver.cpp, layer-rate-bias (Apache-2.0; see LICENSE.predecessor).
// Changes: general targets, Heun endpoint crossing and inward-contact diagnostics.
// Float64 simultaneous GD and Heun steps for the full finite network.
// Neurons that keep the same gates undergo the same 3-by-3 linear map.
// See README for the per-stage check that validates each grouped block.
#include <algorithm>
#include <array>
#include <cmath>
#include <limits>
#include <vector>

using Vec = std::array<double, 3>; // (readout, wx, wy)
using Mat = std::array<Vec, 3>;
constexpr Mat identity{{{1., 0., 0.}, {0., 1., 0.}, {0., 0., 1.}}};

double dot(const Vec &a, const Vec &b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}
Vec apply_map(const Mat &m, const Vec &p) {
  return {dot(m[0], p), dot(m[1], p), dot(m[2], p)};
}

struct Group {
  int mask;
  double min_margin;
  Mat second{};
  std::vector<size_t> members;
};
struct State {
  std::vector<Mat> transforms;
  std::vector<Vec> loose;
};

struct Solver {
  std::vector<Vec> points, grid;
  std::vector<Group> groups;
  std::vector<size_t> loose_ids;
  std::vector<double> residual, target;
  std::vector<int> ever_flip, inward_contact;
  bool diagnostic;
  double tau, step, scale, gamma = 0., max_shift = 0.;
  bool heun;

  int gates(const Vec &p, double *margin = nullptr) const {
    int mask = 0;
    double minimum = std::numeric_limits<double>::infinity();
    for (size_t i = 0; i < grid.size(); ++i) {
      double z = p[1] * grid[i][1] + p[2] * grid[i][2];
      mask |= int(z > 0.) << i;
      minimum = std::min(minimum, std::abs(z));
    }
    if (margin)
      *margin = minimum / std::sqrt(dot(p, p));
    return mask;
  }

  State partition(double threshold) {
    std::vector<int> by_mask(1u << grid.size(), -1);
    groups.clear();
    loose_ids.clear();
    State state;
    for (size_t j = 0; j < points.size(); ++j) {
      const Vec &p = points[j];
      double margin;
      int mask = gates(p, &margin);
      if (!(margin > threshold)) {
        loose_ids.push_back(j);
        state.loose.push_back(p);
        continue;
      }
      int &index = by_mask[mask];
      if (index == -1) {
        index = groups.size();
        groups.push_back({mask, margin, {}, {}});
        state.transforms.push_back(identity);
      }
      auto &group = groups[index];
      group.members.push_back(j);
      group.min_margin = std::min(group.min_margin, margin);
      for (int i = 0; i < 3; ++i)
        for (int k = 0; k < 3; ++k)
          group.second[i][k] += p[i] * p[k];
    }
    return state;
  }
  void add_output(int mask, double ax, double ay) {
    for (size_t i = 0; i < grid.size(); ++i)
      if (mask & (1 << i))
        residual[i] += ax * grid[i][1] + ay * grid[i][2];
      else if (gamma != 0.)
        residual[i] += gamma * (ax * grid[i][1] + ay * grid[i][2]);
  }
  Vec force(int mask) const {
    Vec g{};
    for (size_t i = 0; i < grid.size(); ++i)
      if (mask & (1 << i)) {
        g[1] += residual[i] * grid[i][1];
        g[2] += residual[i] * grid[i][2];
      } else if (gamma != 0.) {
        g[1] += gamma * residual[i] * grid[i][1];
        g[2] += gamma * residual[i] * grid[i][2];
      }
    return g;
  }
  static Vec velocity(const Vec &g, const Vec &p, double tau) {
    return {g[1] * p[1] + g[2] * p[2], tau * p[0] * g[1], tau * p[0] * g[2]};
  }
  bool safe_map(const Mat &m, double margin) {
    double sq = 0.;
    for (int i = 1; i < 3; ++i)
      for (int k = 0; k < 3; ++k)
        sq += std::pow(m[i][k] - identity[i][k], 2);
    double shift = std::sqrt(sq);
    max_shift = std::max(max_shift, shift);
    return shift + 1e-14 < margin;
  }

  // A crossed face is attracting when its two one-sided normal velocities
  // at the starting residual, readout and other gates both point toward it.
  int inward_faces(int changed, int initial_mask, double readout,
                   const Vec &g, const std::vector<double> &r) const {
    int mask = 0;
    while (changed) {
      int i = __builtin_ctz(unsigned(changed));
      int face = 1 << i;
      changed ^= face;
      double normal = g[1]*grid[i][1] + g[2]*grid[i][2];
      double self = r[i] * dot(grid[i], grid[i]);
      double off = normal - ((initial_mask & face) ? self : 0.);
      if (readout*off > 0. && readout*(off+self) < 0.)
        mask |= face;
    }
    return mask;
  }
  // Writes U + step*F(V) into W. U and W may coincide.
  bool stage(const State &u, const State &v, State &w,
             std::vector<int> &masks) {
    std::fill(residual.begin(), residual.end(), 0.);
    for (size_t j = 0; j < groups.size(); ++j) {
      const Mat &m = v.transforms[j];
      if (!safe_map(m, groups[j].min_margin)) return false;
      Vec cov = apply_map(groups[j].second, m[0]);
      add_output(groups[j].mask, dot(m[1], cov), dot(m[2], cov));
    }
    for (size_t j = 0; j < v.loose.size(); ++j) {
      const Vec &p = v.loose[j];
      masks[j] = gates(p);
      add_output(masks[j], p[0] * p[1], p[0] * p[2]);
    }
    for (size_t i = 0; i < grid.size(); ++i)
      residual[i] =
          (target[i] - residual[i] / scale) / (grid.size() * scale);
    for (size_t j = 0; j < groups.size(); ++j) {
      Vec g = force(groups[j].mask);
      const Mat &m = v.transforms[j];
      for (int k = 0; k < 3; ++k) {
        Vec change = velocity(g, {m[0][k], m[1][k], m[2][k]}, tau);
        for (int i = 0; i < 3; ++i)
          w.transforms[j][i][k] = u.transforms[j][i][k] + step * change[i];
      }
    }
    for (size_t j = 0; j < v.loose.size(); ++j) {
      Vec change = velocity(force(masks[j]), v.loose[j], tau);
      for (int i = 0; i < 3; ++i)
        w.loose[j][i] = u.loose[j][i] + step * change[i];
    }
    return true;
  }
  bool block(int steps, double threshold) {
    State current = partition(threshold), trial = current, next = current;
    std::vector<int> masks(current.loose.size());
    std::vector<int> old_masks, flips, contacts;
    std::vector<double> initial_r;
    if (diagnostic) {
      flips.resize(masks.size());
      contacts.resize(masks.size());
    }
    max_shift = 0.;
    for (int k = 0; k < steps; ++k) {
      if (!stage(current, current, trial, masks))
        return false;
      if (heun) {
        if (diagnostic) {
          old_masks = masks;
          initial_r = residual;
        }
        // .5*current + .5*(trial + step*F(trial))
        if (!stage(trial, trial, next, masks))
          return false;
        for (size_t j = 0; j < groups.size(); ++j)
          for (int i = 0; i < 3; ++i)
            for (int l = 0; l < 3; ++l)
              current.transforms[j][i][l] +=
                  .5 * (next.transforms[j][i][l] - current.transforms[j][i][l]);
        for (size_t j = 0; j < current.loose.size(); ++j) {
          double readout = current.loose[j][0];
          for (int i = 0; i < 3; ++i)
            current.loose[j][i] +=
                .5 * (next.loose[j][i] - current.loose[j][i]);
          if (diagnostic) {
            int changed = old_masks[j] ^ gates(current.loose[j]);
            if (changed) {
              flips[j] |= changed;
              Vec g{};
              for (size_t i = 0; i < grid.size(); ++i)
                if (old_masks[j] & (1 << i)) {
                  g[1] += initial_r[i]*grid[i][1];
                  g[2] += initial_r[i]*grid[i][2];
                }
              contacts[j] |= inward_faces(changed, old_masks[j], readout, g, initial_r);
            }
          }
        }
      } else
        std::swap(current, trial);
    }
    if (diagnostic) {
      // An accepted endpoint at a block boundary is never a missed crossing.
      for (size_t j = 0; j < groups.size(); ++j)
        if (!safe_map(current.transforms[j], groups[j].min_margin)) return false;
      for (size_t j = 0; j < loose_ids.size(); ++j) {
        ever_flip[loose_ids[j]] |= flips[j];
        inward_contact[loose_ids[j]] |= contacts[j];
      }
    }
    for (size_t j = 0; j < groups.size(); ++j)
      for (size_t id : groups[j].members)
        points[id] = apply_map(current.transforms[j], points[id]);
    for (size_t j = 0; j < loose_ids.size(); ++j)
      points[loose_ids[j]] = current.loose[j];
    return true;
  }
  double grid_rms() {
    std::fill(residual.begin(), residual.end(), 0.);
    for (const Vec &p : points)
      add_output(gates(p), p[0] * p[1], p[0] * p[2]);
    double ss = 0.;
    for (size_t i = 0; i < grid.size(); ++i)
      ss += std::pow(residual[i] / scale - target[i], 2);
    return std::sqrt(ss / grid.size());
  }
};

// 'iters' is the reported step cap. Set tol=0 for exact prescribed step counts.
static int piecewise_flow(int n, int m, double *raw, const double *x, const double *y,
                         double tau, double step, int iters, double tol, long long *metrics, double gamma) {
  Solver s;
  s.tau = tau;
  s.gamma = gamma;
  s.step = step;
  s.heun = true;
  s.diagnostic = metrics != nullptr;
  s.target.assign(y, y+n);
  if (s.diagnostic) {
    s.ever_flip.resize(m);
    s.inward_contact.resize(m);
  }
  s.scale = std::sqrt(double(m));
  for (int j = 0; j < m; ++j)
    s.points.push_back({raw[3 * j], raw[3 * j + 1], raw[3 * j + 2]});
  for (int i = 0; i < n; ++i)
    s.grid.push_back({0., x[2 * i], x[2 * i + 1]});
  s.residual.resize(n);
  int completed = 0, length = 16;
  double threshold = std::min(1., 5. / s.scale);
  while (completed < iters) {
    int count = std::min(length, iters - completed);
    while (!s.block(count, threshold))
      threshold =
          std::min(2., std::max(2. * threshold, 2. * s.max_shift + 1e-12));
    completed += count;
    if (tol > 0. && s.grid_rms() < tol)
      break;
    threshold = std::min(1., std::max(1e-12, 2. * s.max_shift));
    length = std::min(s.diagnostic && n >= 9 ? 8192 : 1024, 2 * length);
  }
  if (s.diagnostic) {
    metrics[0] = metrics[1] = metrics[2] = 0;
    for (int j = 0; j < m; ++j) {
      metrics[0] += __builtin_popcount(unsigned(s.ever_flip[j]));
      metrics[1] += __builtin_popcount(unsigned(s.inward_contact[j]));
      // Use the identical gate arithmetic at endpoints. Fused BLAS dots can
      // choose a different sign for a neuron resting on a grid hyperplane.
      Vec initial = {raw[3*j], raw[3*j+1], raw[3*j+2]};
      metrics[2] += __builtin_popcount(unsigned(s.gates(initial) ^ s.gates(s.points[j])));
    }
  }
  for (int j = 0; j < m; ++j)
    for (int i = 0; i < 3; ++i)
      raw[3 * j + i] = s.points[j][i];
  return completed;
}

extern "C" int relu_flow(int n, int m, double *raw, const double *x, const double *y,
                         double tau, double step, int iters, double tol, long long *metrics) {
  return piecewise_flow(n, m, raw, x, y, tau, step, iters, tol, metrics, 0.);
}

extern "C" int leaky_flow(int n, int m, double *raw, const double *x, const double *y,
                          double tau, double step, int iters, double tol, double gamma) {
  return piecewise_flow(n, m, raw, x, y, tau, step, iters, tol, nullptr, gamma);
}
