# Non-criticality of odd positive Riemann zeta values

For every integer $k \ge 1$, the positive odd integer $s = 2k + 1$ fails Deligne's criticality hypothesis because the dual archimedean factor $\Gamma_{\mathbb{R}}(1 - s)$ has a simple pole there; symmetrically $s = -2k$ is a simple trivial zero whose derivative relates to $\zeta(2k+1)$ and is governed by Borel regulators rather than Deligne periods.

**Theorem (Hypothesis-removal check for $\zeta(2k+1)$).** Let $k \ge 1$ be an integer, and consider the pure motive $M = \mathbb{Q}(0)$ with $L(M, s) = \zeta(s)$ and archimedean factor $L_\infty(M, s) = \Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$. Then:

1. (**Failure of Deligne criticality**) At $s = 2k + 1$, the primal factor $\Gamma_{\mathbb{R}}(2k + 1)$ is finite and nonzero, whereas the dual factor

    $$
    L_\infty(M^\vee, 1 - s) = \Gamma_{\mathbb{R}}(1 - s)
    $$

    has a simple pole at $s = 2k + 1$ (since $(1 - (2k+1))/2 = -k \in \mathbb{Z}_{\le 0}$). Symmetrically, at $s = -2k$, the primal factor $\Gamma_{\mathbb{R}}(s)$ has a simple pole while $\Gamma_{\mathbb{R}}(1 - s) = \Gamma_{\mathbb{R}}(2k + 1)$ is finite and nonzero. Thus neither $s = 2k + 1$ nor $s = -2k$ is a critical integer in Deligne's sense (for $\mathbb{Q}(2k + 1)$, $H_B^+(\mathbb{Q}(2k + 1)) = 0$ while $H_{\mathrm{dR}}(\mathbb{Q}(2k + 1)) / F^0 H_{\mathrm{dR}}(\mathbb{Q}(2k + 1))$ has dimension $1$, so the Betti–de Rham comparison projected modulo $F^0$ is not an isomorphism, and $I^+$ is undefined outside the critical range).

2. (**Functional equation and Borel regulator**) At $s = -2k$, $\zeta(s)$ has a simple zero whose derivative satisfies

    $$
    \zeta'(-2k) = (-1)^k\,\frac{(2k)!}{2\,(2\pi)^{2k}}\,\zeta(2k + 1) \ne 0.
    $$

    Accordingly, $\zeta(2k + 1)$ and $\zeta'(-2k)$ lie outside Deligne's critical range and are governed instead by Borel's theorem via the one-dimensional regulator map $r_{2k+1}^{\mathrm{Bo}} \colon K_{4k+1}(\mathbb{Z}) \to \mathbb{R}(2k)_+ \cong \mathbb{R}$.

## Depends on

- [Critical integers of a pure motive](../deligne-and-beilinson-conjectures/critical-integers-of-a-motive.md)
- [Deligne periods and criticality for Tate motives](deligne-periods-of-tate-motives.md)
- [Borel's theorem on special values of Dedekind zeta functions](../dirichlet-and-borel-regulators/borel-theorem-on-dedekind-zeta-values.md)
- [Meromorphic continuation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-meromorphic-continuation.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)

## Proof depends on

- [Critical integers of a pure motive](../deligne-and-beilinson-conjectures/critical-integers-of-a-motive.md)
- [Deligne periods and criticality for Tate motives](deligne-periods-of-tate-motives.md)
- [Borel's theorem on special values of Dedekind zeta functions](../dirichlet-and-borel-regulators/borel-theorem-on-dedekind-zeta-values.md)
- [Archimedean factor of an L-datum](../../axiomatic-l-functions/arch-factor.md)
- [Functional equation of Hecke L-functions](../../dirichlet-l-functions/hecke-l-function-functional-equation.md)

## Sources

- Pierre Deligne, *Valeurs de fonctions $L$ et périodes d'intégrales*, Proceedings of Symposia in Pure Mathematics 33, Part 2, American Mathematical Society, 1979, §1.3 and §6.1, <https://doi.org/10.1090/pspum/033.2/546622>.
- Armand Borel, *Cohomologie de $\mathrm{SL}_n$ et valeurs de fonctions zêta aux points entiers*, Annali della Scuola Normale Superiore di Pisa, Classe di Scienze (4) 4 (1977), no. 4, 613–636, <http://www.numdam.org/item/ASNSP_1977_4_4_4_613_0/>.
- Jürgen Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen Wissenschaften 322, Springer, 1999, Chapter VII, §1, Theorem 1.6, <https://doi.org/10.1007/978-3-662-03983-0>.
