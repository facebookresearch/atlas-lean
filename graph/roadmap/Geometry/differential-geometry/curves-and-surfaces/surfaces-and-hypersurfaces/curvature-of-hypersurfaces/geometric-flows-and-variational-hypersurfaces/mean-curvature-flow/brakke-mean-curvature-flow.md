# Brakke weak mean curvature flow of integral varifolds

A Brakke flow is a geometric-measure-theoretic weak solution of mean curvature flow consisting of a one-parameter family of integral varifold weight measures $\{\mu_t\}_{t \ge 0}$ satisfying Brakke's variational inequality against all nonnegative compactly supported test functions.

Fix $n \ge 1$. A family of Radon measures $\{\mu_t\}_{t \ge 0}$ on $\mathbb{R}^{n+1}$ is an $n$-dimensional **integral Brakke flow** if:

1. (**Rectifiability and generalized mean curvature.**) For $\mathcal{L}^1$-almost every $t \ge 0$, $\mu_t$ is the weight measure of an $n$-dimensional integral varifold $V_t$ on $\mathbb{R}^{n+1}$ with locally bounded first variation whose distributional first variation is absolutely continuous with respect to $\mu_t$, represented by a generalized mean curvature vector $\mathbf{H}(\cdot, t) \in L^2_{\mathrm{loc}}(\mu_t; \mathbb{R}^{n+1})$ orthogonal to the approximate tangent plane $T_x \mu_t$ for $\mu_t$-almost every $x$.
2. (**Brakke's inequality.**) For every nonnegative test function $\phi \in C_c^1(\mathbb{R}^{n+1}, [0, \infty))$ and every $t \ge 0$, the upper right Dini derivative obeys

$$\overline{D}_t \int_{\mathbb{R}^{n+1}} \phi\,d\mu_t := \limsup_{s \to t^+} \frac{\int \phi\,d\mu_s - \int \phi\,d\mu_t}{s - t} \le \int_{\mathbb{R}^{n+1}} \left(-\phi |\mathbf{H}|^2 + \langle \nabla \phi, \mathbf{H} \rangle\right) d\mu_t,$$

where the right-hand side is set to $-\infty$ if $\mu_t$ fails to have locally square-integrable generalized mean curvature on $\{\phi > 0\}$.

Every classical smooth mean curvature flow satisfies Brakke's inequality with equality. Brakke (1978) proved global existence of integral Brakke flows (which are not unique and may vanish identically); Ilmanen (1994) constructed nontrivial global integral Brakke flows via elliptic regularization starting from boundaries of sets of finite perimeter or integral cycles (yielding unit-density flows for almost every level when the level-set flow does not fatten), and Kim–Tonegawa (2017) proved global existence of nontrivial Brakke flows for general multi-phase grain-boundary initial data. Huisken's monotonicity formula extends to Brakke flows, and Brakke's and White's local regularity theorems establish local smoothness wherever the Gaussian density is sufficiently close to $1$.

## Depends on

- [Mean curvature flow of hypersurfaces](mean-curvature-flow-of-hypersurfaces.md)
- [Short-time existence and uniqueness of MCF](short-time-existence-and-uniqueness-of-mcf.md)
- [First and second variation of hypersurface area and the Jacobi operator](first-and-second-variation-of-hypersurface-area.md)
- [d-dimensional Hausdorff measure](../../../../../../../MeasureTheory/geometric-measure-theory/hausdorff-measure/d-dimensional-hausdorff-measure/hausdorff-measure.md)

## Proof depends on

- [First and second variation of hypersurface area and the Jacobi operator](first-and-second-variation-of-hypersurface-area.md)
- [Huisken's backward-heat-kernel monotonicity formula for MCF](huisken-monotonicity-formula.md)

## Sources

- K. A. Brakke, [*The Motion of a Surface by Its Mean Curvature*](https://doi.org/10.1515/9781400867431), Mathematical Notes 20, Princeton University Press, 1978, Ch. 3, §3.3 and Ch. 4.
- T. Ilmanen, [*Elliptic Regularization and Partial Regularity for Motion by Mean Curvature*](https://doi.org/10.1090/memo/0520), Mem. Amer. Math. Soc. 108 (1994), no. 520, §§6–8.
- L. Kim and Y. Tonegawa, [*On the mean curvature flow of grain boundaries*](https://doi.org/10.5802/aif.3077), Ann. Inst. Fourier (Grenoble) 67 (2017), 43–142, Theorem 2.4.
- B. White, [*A local regularity theorem for mean curvature flow*](https://doi.org/10.4007/annals.2005.161.1487), Ann. of Math. (2) 161 (2005), 1487–1519, Theorem 3.1.
