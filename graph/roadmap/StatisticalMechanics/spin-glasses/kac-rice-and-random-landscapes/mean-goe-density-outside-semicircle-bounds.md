# Mean GOE density outside the semicircle and uniform exponential bounds

The mean eigenvalue density of a normalized GOE matrix has a precise asymptotic outside the semicircle bulk and uniform exponential upper and lower bounds on the whole real line.

Let $\rho_N$ be the mean empirical spectral density of $\operatorname{GOE}_N(N^{-1})$, whose entries on and above the diagonal are independent centered Gaussians satisfying $\operatorname{Var}(M_{ij})=(1+\delta_{ij})/(2N)$. This normalization has limiting semicircle support $[-\sqrt2,\sqrt2]$. Define

$$
\Phi(x)
:=\left(
-\frac{|x|\sqrt{x^2-2}}2
+\log\frac{|x|+\sqrt{x^2-2}}{\sqrt2}
\right)\mathbf{1}_{\{|x|\ge\sqrt2\}}\le0.
$$

**Lemma (Belius–Černý–Nakajima–Schmidt, 2022, Lemma 2.2).**

1. For every $\delta>0$, uniformly for $|x|>\sqrt2(1+\delta)$,

    $$
    \rho_N(x)
    =
    \frac{e^{N\Phi(x)}}
    {2\sqrt{\pi N}\,(x^2-2)^{1/4}
     (|x|+\sqrt{x^2-2})^{1/2+o(1)}}.
    $$

2. For every $\varepsilon>0$ and all sufficiently large $N$, for every $x\in\mathbb{R}$,

    $$
    e^{N\Phi(x)(1+\varepsilon)-N\varepsilon}
    \le \rho_N(x)
    \le e^{N\Phi(x)(1-\varepsilon)+N\varepsilon}.
    $$

## Depends on

- [Semicircle logarithmic potential and GOE extreme-eigenvalue rate function](goe-determinant-representation-and-semicircle-potential.md): semicircle support and the outside-bulk rate function
- [Joint eigenvalue density of the Gaussian orthogonal and unitary ensembles](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/gaussian-ensembles-joint-eigenvalue-density.md): normalized GOE spectral density

## Proof depends on

- Mehta's Hermite-function formula for $\rho_N$ (Belius–Černý–Nakajima–Schmidt, 2022, Appendix A, Lemma A.1)
- Deift–Gioev uniform Hermite asymptotics in the bulk, outside the bulk, and through the spectral edge (Appendix A, Lemma A.2)
- Airy-function asymptotics at positive and negative infinity (Appendix A, Lemma A.3)

## Expansion

This page is not ready until planned pages are added for the three proof prerequisites above: Mehta's finite-$N$ Hermite-function formula for the GOE density, the Deift–Gioev uniform Hermite asymptotics through the spectral edge, and the Airy-function asymptotics used in the edge regime.

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Lemma 2.2 and Appendix A, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
