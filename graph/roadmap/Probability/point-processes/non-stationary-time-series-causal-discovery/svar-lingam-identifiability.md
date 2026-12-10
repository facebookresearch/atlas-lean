# Identifiability of non-Gaussian structural VAR (VAR-LiNGAM)

In a stable $\mathrm{SVAR}(p)$ model with acyclic instantaneous matrix $B_0$ and mutually independent non-Gaussian innovations, both $B_0$ and all lagged structural matrices $B_1, \dots, B_p$ are uniquely identifiable from the observational process law.

Let $(X_t)_{t \in \mathbb{Z}}$ follow a stable $\mathrm{SVAR}(p)$ process

$$
X_t = B_0 X_t + \sum_{\ell=1}^p B_\ell X_{t-\ell} + \varepsilon_t,
$$

where $B_0 \in \mathbb{R}^{d \times d}$ is permutable to strictly lower-triangular form, the reduced-form lag polynomial $\Phi(z) = I_d - \sum_{\ell=1}^p (I_d - B_0)^{-1} B_\ell z^\ell$ satisfies $\det(\Phi(z)) \ne 0$ for all $|z| \le 1$, and $(\varepsilon_t)_{t \in \mathbb{Z}}$ are i.i.d. innovation vectors whose components $\varepsilon_{t, 1}, \dots, \varepsilon_{t, d}$ are mutually independent, zero-mean, continuous, all non-Gaussian, and have positive finite variances.

Then the joint observational distribution of $(X_t)_{t \in \mathbb{Z}}$ uniquely identifies $(B_0, B_1, \dots, B_p)$ via a two-step algebraic reduction:

1. **Reduced-form identification.** Because $\operatorname{Cov}(u_t) = (I_d - B_0)^{-1} \Sigma_\varepsilon (I_d - B_0)^{-\top} \succ 0$ and the process is stable, the Yule–Walker linear projection equations uniquely identify $\Phi_1, \dots, \Phi_p$ and recover the reduced-form innovations $u_t = X_t - \sum_{\ell=1}^p \Phi_\ell X_{t-\ell}$ almost surely.
2. **Instantaneous and lagged structural identification.** The reduced-form innovations satisfy the contemporaneous linear non-Gaussian acyclic model

$$
u_t = B_0 u_t + \varepsilon_t \iff (I_d - B_0) u_t = \varepsilon_t.
$$

Because $B_0$ is acyclic and all $d$ components of $\varepsilon_t$ are mutually independent and non-Gaussian, multivariate ICA identifiability (Eriksson and Koivunen 2004, Theorem 1; Comon 1994, Theorem 11) together with unique zero-free diagonal permutation and unit-diagonal row normalization (Shimizu et al. 2006, Section 3) uniquely identifies $B_0$, and consequently recovers every lagged structural matrix via

$$
B_\ell = (I_d - B_0) \Phi_\ell \qquad \text{for all } \ell \in \{1, \dots, p\}.
$$

## Depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Stability and causal MA(∞) representation of structural VAR processes](svar-stability-and-causal-ma-representation.md)
- [A reversible linear additive noise model is Gaussian](../../../ComputerScience/machine-learning/probabilistic-graphical-models/additive-noise-models-and-causal-identifiability/gaussian-of-indep-fun-backward.md)

## Proof depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [Stability and causal MA(∞) representation of structural VAR processes](svar-stability-and-causal-ma-representation.md)
- [A reversible linear additive noise model is Gaussian](../../../ComputerScience/machine-learning/probabilistic-graphical-models/additive-noise-models-and-causal-identifiability/gaussian-of-indep-fun-backward.md)
- [Population least-squares characterization](../../linear-models-multivariate/ordinary-least-squares/is-min-on-population-least-squares-iff.md)

## Expansion

Break down into three self-contained sub-results following Hyvärinen et al. (2010), Section 2.2, Eriksson and Koivunen (2004), Theorem 1, and Shimizu et al. (2006), Section 3:

1. **Reduced-form Yule–Walker uniqueness:** prove that nonsingularity of $\operatorname{Cov}(u_t) = (I_d - B_0)^{-1}\Sigma_\varepsilon (I_d - B_0)^{-\top}$ and stability uniquely identify $(\Phi_1, \dots, \Phi_p)$ and the reduced-form innovation process $u_t = (I_d - B_0)^{-1}\varepsilon_t$.
2. **Multivariate ICA identifiability via $d$-variable Darmois–Skitovich:** apply the $d$-variable Darmois–Skitovich theorem to prove that any invertible unmixing matrix $\tilde{W}$ making $\tilde{W} u_t$ independent satisfies $\tilde{W} = D^{-1}\Pi^\top (I_d - B_0)$ (Eriksson and Koivunen 2004, Theorem 1; Comon 1994, Theorem 11).
3. **Acyclic unit-diagonal normalization:** prove that acyclicity of $B_0$ uniquely fixes $\Pi$ via the unique zero-free diagonal permutation and fixes $D$ via unit-diagonal row scaling, yielding $B_0$ and $B_\ell = (I_d - B_0)\Phi_\ell$ (Shimizu et al. 2006, Section 3).

## Sources

- A. Hyvärinen, K. Zhang, S. Shimizu, and P. O. Hoyer, *Estimation of a structural vector autoregression model using non-Gaussianity*, Journal of Machine Learning Research 11 (2010), 1709–1731, [JMLR](https://jmlr.org/papers/v11/hyvarinen10a.html), Section 2.2 and Section 4.
- S. Shimizu, P. O. Hoyer, A. Hyvärinen, and A. Kerminen, *A linear non-Gaussian acyclic model for causal discovery*, Journal of Machine Learning Research 7 (2006), 2003–2030, [JMLR](https://jmlr.org/papers/v7/shimizu06a.html), Section 3.
- J. Eriksson and V. Koivunen, *Identifiability, separability, and uniqueness of linear ICA models*, IEEE Signal Processing Letters 11 (2004), 601–604, [DOI:10.1109/LSP.2004.830118](https://doi.org/10.1109/LSP.2004.830118), Theorem 1.
- P. Comon, *Independent component analysis, a new concept?*, Signal Processing 36 (1994), 287–314, [DOI:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9), Section 3, Theorem 11.
