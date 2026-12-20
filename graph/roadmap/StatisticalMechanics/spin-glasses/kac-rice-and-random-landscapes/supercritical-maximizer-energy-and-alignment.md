# Energy and alignment of the supercritical maximizer

In the topologically trivial regime, the global maximizer has deterministic limiting energy and deterministic alignment with the external-field direction.

Use the external-field mixed spherical Hamiltonian $H_N^h$ on the unit sphere and deterministic direction $\mathbf{u}_N$ from [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md). Thus $\xi(t)=\sum_{p\ge2}a_pt^p$ has nonnegative coefficients, radius of convergence greater than $1$, and at least one positive coefficient; write $\xi'=\xi'(1)$ and $\xi''=\xi''(1)$, so $\xi''\ge\xi'>0$. Assume

$$
h^2>\xi''-\xi'.
$$

Let $\sigma_N^*$ be a global maximizer of $H_N^h$.

**Theorem (Belius–Černý–Nakajima–Schmidt, 2022, Theorem 1.1).** In probability,

$$
\frac1N H_N^h(\sigma_N^*)
\longrightarrow \sqrt{\xi'+h^2},
$$

and

$$
\sigma_N^*\cdot\mathbf{u}_N
\longrightarrow \frac{h}{\sqrt{\xi'+h^2}}.
$$

Under the equivalent radius-$\sqrt N$ normalization, the second limit is the normalized overlap $R(\sigma_N^*,\mathbf{u}_N)$.

## Depends on

- [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md): critical-point counts restricted by energy, radial derivative, and alignment
- [Joint value, gradient, Hessian, and radial-derivative law of a mixed spherical field](mixed-spherical-field-joint-derivative-law.md): conditional law of $H_N$ given $\partial_rH_N$
- [Field-regime maximizers of the external-field Kac–Rice exponent](external-field-kac-rice-exponent-maximizers.md): the supercritical values $\gamma_*=h/\sqrt{\xi'+h^2}$ and $x_*$

## Proof depends on

- [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md): expectations of critical points restricted away from the limiting energy and alignment
- [Joint value, gradient, Hessian, and radial-derivative law of a mixed spherical field](mixed-spherical-field-joint-derivative-law.md): the conditional Gaussian law that sends $x_*$ to the energy $\sqrt{\xi'+h^2}$
- [Field-regime maximizers of the external-field Kac–Rice exponent](external-field-kac-rice-exponent-maximizers.md): exponential suppression away from $\pm(x_*,\gamma_*)$

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Theorem 1.1, equations (1.5)–(1.6), and Lemmas 6.1–6.3, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
