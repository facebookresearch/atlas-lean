# Exact mean critical-point asymptotic above the trivialization field

Above the external-field threshold, the two symmetric saddles of the Kac–Rice integral contribute a total limiting mean of two critical points.

Use the external-field mixed spherical Hamiltonian and total critical-point count $\mathcal{N}_N$ from [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md), and the exponent $F$ and supercritical saddle $(x_*,\gamma_*)$ from [Field-regime maximizers of the external-field Kac–Rice exponent](external-field-kac-rice-exponent-maximizers.md). Assume

$$
h^2>\xi''-\xi'.
$$

**Theorem (Belius–Černý–Nakajima–Schmidt, 2022, Theorem 1.2(i)).**

$$
\mathbb{E}[\mathcal{N}_N]=2+o(1),
\qquad\text{and hence}\qquad
\lim_{N\to\infty}\mathbb{E}[\mathcal{N}_N]=2.
$$

## Proof

Here $\eta_*=(x_*+h\gamma_*)/\sqrt{2\xi''}>\sqrt2$, so the saddle lies strictly outside the semicircle bulk, and

$$
\det\nabla^2F(x_*,\gamma_*)
=
\frac{2(\xi'+h^2)^3}
{(h^2+\xi'-\xi'')(\xi')^2(\xi'+\xi'')}.
$$

The second-order Laplace expansion uses the outside-bulk mean-GOE-density prefactor at $(x_*,\gamma_*)$. The saddle $(-x_*,-\gamma_*)$ has the same contribution by symmetry, and their contributions sum to $2+o(1)$.

## Depends on

- [Exact finite-dimensional Kac–Rice formula with an external field](external-field-finite-dimensional-kac-rice-formula.md): exact finite-$N$ prefactor and two-dimensional integral
- [Field-regime maximizers of the external-field Kac–Rice exponent](external-field-kac-rice-exponent-maximizers.md): the two supercritical saddles and their common exponent
- [Mean GOE density outside the semicircle and uniform exponential bounds](mean-goe-density-outside-semicircle-bounds.md): precise GOE density asymptotic outside the semicircle bulk

## Proof depends on

- [Field-regime maximizers of the external-field Kac–Rice exponent](external-field-kac-rice-exponent-maximizers.md): localization to neighborhoods of $\pm(x_*,\gamma_*)$
- [Mean GOE density outside the semicircle and uniform exponential bounds](mean-goe-density-outside-semicircle-bounds.md): the outside-bulk density prefactor at $\eta_*$

## Sources

- D. Belius, J. Černý, S. Nakajima, and M. A. Schmidt, "Triviality of the Geometry of Mixed $p$-Spin Spherical Hamiltonians with External Field", *Journal of Statistical Physics* 186 (2022), article 12, Theorem 1.2(i) and §5, [doi:10.1007/s10955-021-02855-6](https://doi.org/10.1007/s10955-021-02855-6).
