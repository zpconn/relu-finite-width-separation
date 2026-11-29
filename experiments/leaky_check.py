"""Independent direct Heun and static-Jacobian checks of the grouped implementation."""
import argparse
from pathlib import Path
import numpy as np
import leaky


def direct(p, x, y, tau, gamma):
    a, w = p[:, 0], p[:, 1:]
    z = x @ w.T
    h = np.maximum(z, gamma*z)
    g = np.where(z>0., 1., gamma)
    v = (y - h @ a / np.sqrt(len(p))) / (len(x) * np.sqrt(len(p)))
    return np.column_stack((v @ h, tau*a[:, None] * (g.T @ (v[:, None]*x))))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--library', required=True, type=Path)
    args = parser.parse_args()
    leaky.setup(args.library)
    count = 0
    max_error = 0.
    max_static_error = 0.
    for n in (3, 5, 7):
        angles = 2*np.pi*np.arange(n)/n
        x = np.column_stack([np.cos(angles), np.sin(angles)])
        y = np.ascontiguousarray(1 + x[:, 0])
        rng = np.random.default_rng(93894+n)
        p = rng.standard_normal((512, 3))
        a, w = p[:, 0], p[:, 1:]
        z = x @ w.T
        radius = np.linalg.norm(w, axis=1)
        for gamma in leaky.GAMMAS:
            _, _, refs = leaky.static_references(p, x, y, gamma)
            for tau, ref in zip((.5, 2.), refs):
                s, g = np.maximum(z, gamma*z), np.where(z>0,1.,gamma)
                jac = np.column_stack((s, *(np.sqrt(tau)*a*g*x[:, j, None] for j in (0, 1)))) / np.sqrt(len(p))
                # Closed full-circle features and radial derivative, including the (1-gamma) scaling.
                qjac = (1-gamma)*np.concatenate((radius, *(np.sqrt(tau)*a*w[:,j]/radius for j in (0,1)))) / (np.pi*np.sqrt(len(p)))
                q0 = (1-gamma) * np.dot(a, radius)/(np.pi*np.sqrt(len(p)))
                expected = q0 + (qjac @ jac.T) @ np.linalg.solve(jac @ jac.T, y - s @ a/np.sqrt(len(p)))
                max_static_error = max(max_static_error, abs(ref-expected))
                assert abs(ref - expected) < 1e-11
                steps, h = 128, .25
                grouped = p.copy()
                assert leaky.FLOW(n, len(grouped), grouped, x, y, tau, h, steps, 0., gamma) == steps
                plain = p.copy()
                for _ in range(steps):
                    v = direct(plain, x, y, tau, gamma)
                    plain += h/2 * (v + direct(plain + h*v, x, y, tau, gamma))
                assert np.any((x @ plain[:, 1:].T > 0) != (z > 0))
                error = np.max(np.abs(grouped - plain))
                assert error < 1e-10
                count += 1
                max_error = max(error, max_error)
    print(f'{count} trajectories cross a gate and agree; max parameter error {max_error:.3g}, max static endpoint error {max_static_error:.3g}')


if __name__ == '__main__':
    main()
