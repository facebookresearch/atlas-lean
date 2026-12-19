# Topological trivialization above the external-field threshold

Once the external field exceeds the threshold, the mixed spherical landscape has exactly one global maximum and one global minimum with probability tending to one.

Use the external-field mixed spherical Hamiltonian $H_N^h$ and total number of critical points $\mathcal{N}_N$ from [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md), and set

$$
h_c:=\sqrt{\xi''-\xi'}.
$$

**Theorem (Belius–Černý–Nakajima–Schmidt, 2022, Theorem 1.1).** If $h>h_c$, then

$$
\lim_{N\to\infty}
\mathbb{P}\bigl(
\mathcal{N}_N=2
\text{ and the two critical points are one global maximum and one global minimum}
\bigr)=1.
$$

## Proof

Every differentiable function on the compact sphere has a global maximum and a global minimum, both critical, so $\mathcal{N}_N\ge2$. Therefore

$$
\mathbb{P}(\mathcal{N}_N>2)
\le \mathbb{E}[\mathcal{N}_N-2]
\longrightarrow 0
$$

by the exact mean asymptotic.

## Depends on

- [Exact mean critical-point asymptotic above the trivialization field](external-field-exact-mean-critical-point-asymptotic.md): $\mathbb{E}[\mathcal{N}_N]\to2$
- [Riemannian gradient and Hessian on the sphere](riemannian-gradient-and-hessian-on-the-sphere.md): maxima and minima are spherical critical points
- [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md)

## Proof depends on

- [Exact mean critical-point asymptotic above the trivialization field](external-field-exact-mean-critical-point-asymptotic.md): Markov's inequality applied to the nonnegative integer $\mathcal{N}_N-2$

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Theorem 1.1, equation (1.4), and the observation after Theorem 1.2, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
- Y. V. Fyodorov and P. Le Doussal, "Topology Trivialization and Large Deviations for the Minimum in the Simplest Random Optimization", *Journal of Statistical Physics* 154 (2014), 466–490, the spherical $p=2$ case, [doi:10.1007/s10955-013-0838-1](https://doi.org/10.1007/s10955-013-0838-1).
