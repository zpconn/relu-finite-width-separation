// Exact gated-moment compression for three-node mirrored Heun flow.
// Reuse the released implementation of a Heun stage and the near-neuron partition.
#include "relu_flow.cpp"
#include <cstdint>
#ifdef N3_REFERENCE_REDUCTIONS
#include <cfloat>
static_assert(LDBL_MANT_DIG >= 64, "The independent reduction requires extended precision");
#endif

namespace n3 {
constexpr int masks = 8;
constexpr int shells = 12; // initial radii 2^-9,...,2^1 and overflow
struct Permanent {
  Mat moment{}, transform=identity;
  double margin=2.;
  bool present=false;
};
struct Snapshot {
  double time=0., rms=0.;
  Vec error{};
  std::array<Mat,masks> transforms;
  std::vector<Vec> near;
};
Mat product(const Mat &a,const Mat &b) {
  Mat c{};
  for (int i=0;i<3;++i) for(int j=0;j<3;++j)
    for(int k=0;k<3;++k)c[i][j]+=a[i][k]*b[k][j];
  return c;
}
Mat covariance(const Permanent &g) {
  Mat ms=product(g.transform,g.moment),out{};
  for (int i=0;i<3;++i)for(int j=0;j<3;++j)out[i][j]=dot(ms[i],g.transform[j]);
  return out;
}
double norm(const Mat &m) {
  double sum=0.;
  for(const auto &v:m)sum+=dot(v,v);
  return std::sqrt(sum);
}
double hidden_shift(const Mat &m) {
  double sum=0.;
  for (int i=1;i<3;++i)for(int j=0;j<3;++j)sum+=std::pow(m[i][j]-identity[i][j],2);
  return std::sqrt(sum);
}

struct Compressed {
  Solver s;
  std::array<Permanent,masks> broad{};
#ifdef N3_REFERENCE_REDUCTIONS
  using WideMat=std::array<std::array<long double,3>,3>;
  std::array<WideMat,masks> wide_moments{};
#endif
  std::vector<unsigned char> mask_by_pair;
  std::vector<Snapshot> snaps;
  const double *raw;
  std::int64_t half;
  double threshold;
  Compressed(const double *raw_, std::int64_t b,double const *x,double const *y,
             double tau,double step,double cutoff):raw(raw_),half(b),threshold(cutoff) {
    s.tau=tau;s.step=step;s.scale=std::sqrt(2.*b);s.heun=true;s.gamma=0.;
    s.diagnostic=false;s.target.assign(y,y+3);s.residual.resize(3);
    for(int i=0;i<3;++i)s.grid.push_back({0.,x[2*i],x[2*i+1]});
    if(raw_) {
      mask_by_pair.resize(b);
      absorb(raw_,size_t(b),mask_by_pair.data());
    }
  }
  void absorb(const double *triples,size_t count,unsigned char *masks_out=nullptr){
    for(size_t j=0;j<count;++j){
      Vec p={triples[3*j],triples[3*j+1],triples[3*j+2]};
      double margin;int mask=s.gates(p,&margin);
      if(margin<=threshold) {
        if(masks_out)masks_out[j]=255;
        s.points.push_back(p);
        p[0]=-p[0];s.points.push_back(p);
      } else {
        if(masks_out)masks_out[j]=mask;
        auto &g=broad[mask];g.present=true;g.margin=std::min(g.margin,margin);
#ifdef N3_REFERENCE_REDUCTIONS
        auto &moment=wide_moments[mask];
        moment[0][0]+=2.L*p[0]*p[0];
        for(int i=1;i<3;++i)for(int k=1;k<3;++k)moment[i][k]+=2.L*p[i]*p[k];
#else
        g.moment[0][0]+=2*p[0]*p[0];
        for(int i=1;i<3;++i)for(int k=1;k<3;++k)g.moment[i][k]+=2*p[i]*p[k];
#endif
      }
    }
#ifdef N3_REFERENCE_REDUCTIONS
    for(int k=0;k<masks;++k)for(int i=0;i<3;++i)for(int j=0;j<3;++j)
      broad[k].moment[i][j]=double(wide_moments[k][i][j]);
#endif
  }

  bool block(int steps,double local_margin) {
    State current=s.partition(local_margin);
    const size_t locals=s.groups.size();
    std::vector<int> broad_ids;
    for(int k=0;k<masks;++k)if(broad[k].present) {
      auto &g=broad[k];
      // For every original member, ||(M T-I)_hidden|| <=
      // ||(M-I)_hidden|| ||T|| + ||(T-I)_hidden||. The released
      // per-stage margin check thus also certifies the global frozen mask.
      double safe=(g.margin-hidden_shift(g.transform))/norm(g.transform);
      s.groups.push_back({k,safe,covariance(g),{}});
      current.transforms.push_back(identity);
      broad_ids.push_back(k);
    }
    State trial=current,next=current;
    std::vector<int> gates(current.loose.size());
    s.max_shift=0.;
    for(int it=0;it<steps;++it){
      if(!s.stage(current,current,trial,gates) || !s.stage(trial,trial,next,gates))return false;
      for(size_t j=0;j<s.groups.size();++j)
        for(int i=0;i<3;++i)for(int k=0;k<3;++k)
          current.transforms[j][i][k]+=.5*(next.transforms[j][i][k]-current.transforms[j][i][k]);
      for(size_t j=0;j<current.loose.size();++j)
        for(int i=0;i<3;++i)current.loose[j][i]+=.5*(next.loose[j][i]-current.loose[j][i]);
    }
    for(size_t j=0;j<s.groups.size();++j)
      if(!s.safe_map(current.transforms[j],s.groups[j].min_margin))return false;
    for(size_t j=0;j<locals;++j)
      for(auto id:s.groups[j].members)s.points[id]=apply_map(current.transforms[j],s.points[id]);
    for(size_t j=0;j<s.loose_ids.size();++j)s.points[s.loose_ids[j]]=current.loose[j];
    for(size_t j=0;j<broad_ids.size();++j){
      auto &g=broad[broad_ids[j]];
      g.transform=product(current.transforms[locals+j],g.transform);
    }
    return true;
  }

  Vec error() {
#ifdef N3_REFERENCE_REDUCTIONS
    // Independently sum signed grid outputs in extended precision to diagnose
    // the cancellation floor of the production block-end residual calculation.
    std::array<long double,3> values{};
    auto add=[&](int mask,long double ax,long double ay){
      for(int i=0;i<3;++i)if(mask&(1<<i))values[i]+=ax*s.grid[i][1]+ay*s.grid[i][2];
    };
    for(int k=0;k<masks;++k)if(broad[k].present){
      Mat cov=covariance(broad[k]);add(k,cov[0][1],cov[0][2]);
    }
    for(const auto &p:s.points)add(s.gates(p),static_cast<long double>(p[0])*p[1],
                                   static_cast<long double>(p[0])*p[2]);
    Vec e;
    for(int i=0;i<3;++i)e[i]=double(values[i]/s.scale-s.target[i]);
    return e;
#else
    std::fill(s.residual.begin(),s.residual.end(),0.);
    for(int k=0;k<masks;++k)if(broad[k].present){
      Mat cov=covariance(broad[k]);s.add_output(k,cov[0][1],cov[0][2]);
    }
    for(const auto &p:s.points)s.add_output(s.gates(p),p[0]*p[1],p[0]*p[2]);
    Vec e;
    for(int i=0;i<3;++i)e[i]=s.residual[i]/s.scale-s.target[i];
    return e;
#endif
  }

  void save(double time, const Vec &e){
    Snapshot snap;
    snap.time=time;snap.error=e;snap.rms=std::sqrt(dot(e,e)/3);
    snap.near=s.points;
    for(int k=0;k<masks;++k)snap.transforms[k]=broad[k].transform;
    snaps.push_back(std::move(snap));
  }

  bool integrate(int cap,double tol,int prescribed) {
    double cutoff=std::min(1.,5./s.scale);
    int count=0,length=16;
    while(count<cap) {
      int steps=std::min(length,cap-count);
      while(!block(steps,cutoff)) {
        if(cutoff>=2.)return false;
        cutoff=std::min(2.,std::max(2*cutoff,2*s.max_shift+1e-12));
      }
      count+=steps;
      Vec e=error();double rms=std::sqrt(dot(e,e)/3);
      if(!prescribed && snaps.empty() && (rms<=tol||count==cap))save(count*s.step,e);
      if(count==cap || (!prescribed && rms<=tol*.001)){
        save(count*s.step,e);break;
      }
      cutoff=std::min(1.,std::max(1e-12,2.*s.max_shift));
      length=std::min(1024,2*length);
    }
    return true;
  }

  void observe_chunk(const Snapshot &state,const double *triples,size_t count,
                     const unsigned char *labels,size_t &near_idx,long double &mean,
                     std::array<long double,shells> &radial,double *rows=nullptr) const {
    for(size_t j=0;j<count;++j){
      Vec p={triples[3*j],triples[3*j+1],triples[3*j+2]},plus,minus;
      int k;
      if(labels)k=labels[j];
      else {
        double margin;k=s.gates(p,&margin);
        if(margin<=threshold)k=255;
      }
      double ax,da,dwx,dwy,wx,wy;
      if(k==255){
        plus=state.near[near_idx++];minus=state.near[near_idx++];
        ax=.5*(plus[0]+minus[0]);da=.5*(plus[0]-minus[0]);
        dwx=.5*(plus[1]-minus[1]);dwy=.5*(plus[2]-minus[2]);
        wx=.5*(plus[1]+minus[1]);wy=.5*(plus[2]+minus[2]);
      } else {
        const Mat &T=state.transforms[k];
        ax=T[0][1]*p[1]+T[0][2]*p[2];da=T[0][0]*p[0];
        wx=T[1][1]*p[1]+T[1][2]*p[2];wy=T[2][1]*p[1]+T[2][2]*p[2];
        dwx=T[1][0]*p[0];dwy=T[2][0]*p[0];
        plus={ax+da,wx+dwx,wy+dwy};minus={ax-da,wx-dwx,wy-dwy};
      }
      double rp=std::sqrt(plus[1]*plus[1]+plus[2]*plus[2]);
      double rm=std::sqrt(minus[1]*minus[1]+minus[2]*minus[2]);
#ifdef N3_REFERENCE_REDUCTIONS
      // Direct signed products for the two members, without the production
      // difference-of-squares identity. Cast before multiplying or taking roots.
      auto signed_norm=[](const Vec &z) {
        const long double x=z[1],y=z[2];
        return z[0]*std::sqrt(x*x+y*y);
      };
      mean+=signed_norm(plus)+signed_norm(minus);
#else
      double sum=rp+rm;
      if(sum>0)mean+=ax*sum+da*4*(wx*dwx+wy*dwy)/sum;
#endif
      double r0=std::sqrt(p[1]*p[1]+p[2]*p[2]);
      int shell=r0>0?std::clamp(std::ilogb(r0)+10,0,shells-1):0;
      // Recover the radial curvature remainder separately for each member.
      // The signed projections use the initial unit direction; a reversed
      // vector has no subtractive cancellation in norm minus projection.
      double ux=r0>0?p[1]/r0:0.,uy=r0>0?p[2]/r0:0.;
      auto rem=[&](const Vec &z,double radius){
        double proj=z[1]*ux+z[2]*uy,trans=z[2]*ux-z[1]*uy;
        return r0>0 && proj>=0 && radius+proj>0 ? trans*trans/(radius+proj) : radius-proj;
      };
      radial[shell]+=plus[0]*rem(plus,rp)+minus[0]*rem(minus,rm);
      if(rows)for(int i=0;i<3;++i){ rows[6*j+i]=plus[i];rows[6*j+3+i]=minus[i]; }
    }
  }

  void pack(const Snapshot &state,long double mean,
            const std::array<long double,shells> &radial,double *result) const {
    double div=std::acos(-1.)*s.scale;
    result[0]=state.time;result[1]=state.rms;result[2]=double(mean/div);
    for(int i=0;i<3;++i)result[3+i]=state.error[i];
    for(int k=0;k<shells;++k)result[6+k]=double(radial[k]/div);
  }

  void materialize(const Snapshot &state,double *result,double *rows=nullptr) const {
    long double mean=0.;
    std::array<long double,shells> radial{};
    size_t near_idx=0;
    observe_chunk(state,raw,size_t(half),mask_by_pair.data(),near_idx,mean,radial,rows);
    pack(state,mean,radial,result);
  }
};
} // namespace n3

extern "C" int n3_step(const double *raw,int half,const double *x,const double *y,
                       double tau,double step,int cap,double tol,int prescribed,
                       double *out,double *coordinates){
  for(double threshold: {24.,48.,96.,192.}){
    n3::Compressed c(raw,half,x,y,tau,step,threshold/std::sqrt(2.*half));
    if(!c.integrate(cap,tol,prescribed))continue;
    for(size_t i=0;i<c.snaps.size();++i)
      c.materialize(c.snaps[i],out+(6+n3::shells)*i,i+1==c.snaps.size()?coordinates:nullptr);
    return c.snaps.size();
  }
  return -1;
}
