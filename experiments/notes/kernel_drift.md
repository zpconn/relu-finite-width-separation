# What changes in the empirical tangent kernel?

We recorded the complete training matrix and its population row along 288 paired-initialization trajectories for the target $y=1+\cos u$. Every combination of $N=3,5$, six widths from 512 to 524,288, and $\tau=1/2,2$ uses the same 12 seed families as experiment 1D (seeds 0–11). The grouped ReLU solver advances both parameter layers by Heun steps of $1/4$ through times 0, 1, 4, 16 and 64. Each interval ends at its exact prescribed step count. A second run uses $h=1/16$ on seeds 0–3 at the smallest and largest widths. These finite-time observations cover part of the trajectory to the interpolation endpoint. [Raw snapshots](../results/kernel_drift.npz) · [Pointwise summaries](../results/kernel_drift.csv) · [Step-refined summaries](../results/kernel_drift_refined.csv)

## Projected rate and decomposition

Write $A=JJ^T/N$, $q=J_Q J^T/N$ with the factors $\sqrt\tau$ included in both hidden-layer Jacobians. Then $\dot r=-Ar$, $\dot Y=-qr$. With $p=b\mathbf1^T/N$, $r=f-y$, and $\delta$ denoting subtraction of the same draw at time zero, we report
$$-N^2\delta(q-pA)r.$$
The sign is that of the change in the instantaneous derivative of $N^2(Y-pr)$ when the kernel is replaced, holding the supplied residual fixed. The CSV evaluates the quantity with the actual residual (`n2_rate`) and with the deterministic residual $r_K=-\exp[-tK/N]y$ (`n2_rate_kernel`), where $K$ is the unnormalized population Gram. It also reports the contribution of $q$ alone to the latter rate, and the contribution of the constant Fourier component of $r_K$ to the full rate. The remaining component of $r_K$ is proportional to the target's first harmonic.

For the readout channel the training feature is $(w\cdot x)_+$ and its population mean is $\|w\|/\pi$. For the hidden channel they are $a g_x x$ and $aw/(\pi\|w\|)$, respectively, with $g_x=\mathbf1_{w\cdot x>0}$. Each matrix or row is the neuron average of feature products, divided by $N$. The archive also evaluates the hidden channel with **initial training gates at the current parameters**. Subtracting that quantity from the live hidden channel isolates the change from replacing those gates at fixed $a(t),w(t)$. Adding it to the motion measured at initial gates exactly recovers the hidden change. All channels use the live population mean. This is an algebraic allocation on one trajectory. The separate frozen-gate training ablation in 1A changes the trajectory itself.

## Gate changes contribute chiefly through coupling of the first harmonic to the mean

At $m=524288$ and $t=4$, the table gives $\sqrt m$ times each channel's projected rate evaluated on $r_K$. The displayed intervals are pointwise 95% Student half-widths over the 12 seeds. The last column is the gate-change rate using only the constant component of $r_K$.

| $N$ | $\tau$ | Readout | Hidden at initial gates | Hidden gate change | Constant component of gate change |
|---:|---:|---:|---:|---:|---:|
| 3 | 0.5 | <0.00001 in magnitude | −0.00029 | 0.04193 ± 0.00351 | 0.000067 |
| 3 | 2 | 0.00004 | −0.00437 | 0.14531 ± 0.00657 | 0.001241 |
| 5 | 0.5 | −0.00001 | −0.00090 | 0.06943 ± 0.00871 | 0.000428 |
| 5 | 2 | 0.00003 | −0.01384 | 0.36339 ± 0.02897 | 0.006153 |

At $N=5$ the gate-change statistic in increasing width order is 0.146, 0.121, 0.092, 0.070, 0.069 and 0.069 for the slow copy. It is 0.590, 0.603, 0.474, 0.436, 0.405 and 0.363 for the fast copy. Both scales give a positive shift, compatible in sign with the positive single-copy endpoint shifts in 1D. The larger fast-copy shift reduces the slow-minus-fast contrast. Refinement from $1/4$ to $1/16$ at the largest width changes the same-seed mean gate-change rates in the table by +0.00083, +0.00061, +0.00044 and +0.00251 respectively. Four observation intervals cannot determine an infinite-time integral.

There is an exact geometric reason to inspect off-diagonal Fourier terms. With strict binary gates and any nonzero $w$, the active nodes form a consecutive arc of length $k=(N-1)/2$ or $(N+1)/2$. Its normalized direction sum has norm $|\sin(k\pi/N)|/[N\sin(\pi/N)]$, the same for both $k$. Therefore $\mathbf1^T A_{\rm hidden}\mathbf1/N$, the hidden training Gram's constant-mode diagonal, depends on the readouts but is invariant under a change between realizable binary semicircle masks at fixed readouts. The matrix–residual projection can still detect a strong coupling of the mean to the first harmonic, as the table shows. Every Fourier diagonal $v_k^*\delta A v_k$ up to the Nyquist frequency is recorded as `lambda_k`, with $\|v_k\|=1$. A fractional gate along an attracting face has a different squared norm. This binary-mask invariance concerns the sampled numerical tangent matrices and does not establish a corresponding invariance for the tangent matrix of a sliding solution.

## Energy in the quadrature error

For each layer with per-neuron feature $J_j(x)$ we report the change in $m^{-1}\sum_j\|(Q_N-Q)J_j\|^2$, including the rate factor $\tau$ for hidden features. The discrepancy collects Fourier multiples of the grid frequency for each neuron, with their phases. It measures squared grid-to-population error. It does not recover a separate Fourier power spectrum at frequencies beyond Nyquist.

At $N=5,m=524288,t=4$, the gate replacement contributes $-0.000095\pm0.000065$ to this $\sqrt m$-scaled hidden energy change in the slow copy and $-0.00256\pm0.00103$ in the fast copy. The **net** hidden energy changes are both positive, $+0.000025\pm0.000016$ and $+0.000724\pm0.000198$. Holding the continuous parameter values fixed reveals a larger reduction from gate replacement in the fast copy, while the full observable increases from initialization. These measurements support gate involvement and identify the Fourier coupling. A claim of overall alias-energy loss would conflict with the measured quantity at this snapshot.

## Reproduction and archive layout

Run the commands from the `experiments/` directory.

```sh
g++ -O3 -std=c++17 -fPIC -shared relu_flow.cpp -o /tmp/kernel_drift_flow.so
export OPENBLAS_NUM_THREADS=1
python3 kernel_drift_check.py
python3 kernel_drift.py --library /tmp/kernel_drift_flow.so
python3 kernel_drift.py --library /tmp/kernel_drift_flow.so --seeds 4 --step .0625 --widths 512 524288 --workers 2 --output results/kernel_drift_refined
```

Use new output prefixes when regenerating alongside the checked-in data. NPZ files give axis coordinates `seed,m,tau,time,channel`. The datasets `A_3,q_3,energy_3,f_3,Y_3` and their $N=5$ counterparts store normalized Grams, normalized rows, quadrature error energies, grid outputs and population means. Layer arrays store the hidden channels **before** applying $\tau$ so both Jacobian contributions can be reconstructed. Grid/population outputs have no channel axis. The CSV includes $\tau$ in hidden-channel quantities. Its `_ci` fields give Student half-widths in original units. The explicit-Jacobian check verifies the layer normalization, energy definition and derivative sign against a directional finite difference. [Measurement code](../kernel_drift.py) · [Independent check](../kernel_drift_check.py)
