# Sharp smoothed Gaussian projection moment from a Gram bound

Let $d,m\ge1$ and $p\ge2$ be integers, and let $\beta>m+p-2$ and $H,R>0$. Let $\mu$ be a finite Borel measure on Euclidean $\mathbb R^d$, with support in the closed ball $\overline B(z,R)$ and with

$$
\mu(\overline B(x,r))\le H r^\beta\qquad(x\in\mathbb R^d,\ r>0).
$$

Let $\phi:\mathbb R\to[0,\infty]$ be measurable with $\int\phi=1$ for real Lebesgue measure. With independent standard Gaussian rows of law $\gamma_m$, reference $\nu=\gamma_m\otimes\operatorname{vol}_m$, and $J_j=1+3^j2^\beta m/(\beta-j-m)$, put

$$
U_\phi(A,y)=\int\prod_{i=1}^m\phi(y_i-\langle A_i,s\rangle)\,d\mu(s).
$$

Then

$$
\int U_\phi^p\,d\nu\le (2\pi)^{-m(p-1)/2} H^p R^{\beta p-m(p-1)}\prod_{j=0}^{p-2}J_j.
$$

All integrals of nonnegative functions are extended. The same scalar smoothing density is used in each label coordinate; it need not be Gaussian.

## Depends on

- [Noiseless Gaussian row and label density models](../gaussian-projection-density-model.md)
- [Ambient closed-ball growth of a finite measure](ambient-ball-growth.md)

## Proof depends on

- [Inverse Gram-volume moment under bounded-support ball growth](ambient-inverse-gram-moment.md)
- [Affine Gram volume factors into successive distances](affine-gram-factorization.md)
- [Density of a nonsingular multivariate Gaussian](../../../distributions/continuous/multivariate-normal-distribution/gaussian-density/multivariate-gaussian-eq-with-density.md)

## Sources

- [The Gaussian comparison through triangular coordinates and the Gaussian peak](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/SharpGaussian.lean#L19-L103)
- [Normalized replica kernel and `sharp_projectionSmoothing_moment` at $p=n+1$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/SharpGaussian.lean#L129-L195)
- [Use at the selected exponent $p$](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Probability/MemoryPrecision/FiniteDensity.lean#L200-L211)
- [Lemma 3.4, pp. 10–11, for Gaussian smoothing only](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Memory-and-precision-in-noiseless-Gaussian-regression-September-27-2026/paper.pdf#page=10) (accompanying preprint, 27 September 2026).
