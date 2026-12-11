# Non-criticality of odd positive Riemann zeta values

For every integer $k \ge 1$, the positive odd integer $s = 2k + 1$ fails Deligne's criticality hypothesis because the dual archimedean factor $\Gamma_{\mathbb{R}}(1 - s)$ has a simple pole there; symmetrically $s = -2k$ is a simple trivial zero whose derivative relates to $\zeta(2k+1)$ and is governed by Beilinson–Borel regulators rather than Deligne periods.

**Theorem (Hypothesis-removal check for $\zeta(2k+1)$).** Let $k \ge 1$ be an integer, and consider the pure motive $M = \mathbb{Q}(0)$ with $L(M, s) = \zeta(s)$ and archimedean factor $L_\infty(M, s) = \Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$. Then:

1. (**Failure of Deligne criticality**) At $s = 2k + 1$, the primal factor $\Gamma_{\mathbb{R}}(2k + 1)$ is finite and nonzero, whereas the dual factor

$$
L_\infty(M^\vee, 1 - s) = \Gamma_{\mathbb{R}}(1 - s)
$$

has a simple pole at $s = 2k + 1$ (since $(1 - (2k+1))/2 = -k \in \mathbb{Z}_{\le 0}$). Symmetrically, at $s = -2k$, the primal factor $\Gamma_{\mathbb{R}}(s)$ has a simple pole while $\Gamma_{\mathbb{R}}(1 - s) = \Gamma_{\mathbb{R}}(2k + 1)$ is finite and nonzero. Thus neither $s = 2k + 1$ nor $s = -2k$ is a critical integer in Deligne's sense, and $I^+(\mathbb{Q}(2k+1))$ fails to yield a period explaining $\zeta(2k+1)$ ($H_B^+(\mathbb{Q}(2k+1)) = 0$ while $\dim_{\mathbb{Q}}(H_{\mathrm{dR}}/F^-) = 1$).
2. (**Functional equation and Beilinson–Borel regulator interpretation**) At $s = -2k$, $\zeta(s)$ has a simple zero whose derivative satisfies

$$
\zeta'(-2k) = (-1)^k\,\frac{(2k)!}{2\,(2\pi)^{2k}}\,\zeta(2k + 1) \ne 0.
$$

Accordingly, $\zeta(2k+1)$ and $\zeta'(-2k)$ fall outside Deligne's period conjecture and instead enter Borel's theorem and Beilinson's conjecture via the one-dimensional real Deligne cohomology $H^1_{\mathcal{D}}(\operatorname{Spec}\mathbb{Q}_{/\mathbb{R}}, \mathbb{R}(2k+1)) \cong \mathbb{R}$ and the regulator $r_{2k+1} \colon K_{4k+1}(\mathbb{Z}) \otimes \mathbb{Q} \to \mathbb{R}$, with $\zeta'(-2k)/R_{2k+1}(\mathbb{Q}) \in \mathbb{Q}^\times$ and $\zeta(2k+1) / (\pi^{2k} R_{2k+1}(\mathbb{Q})) \in \mathbb{Q}^\times$.

## Proof sketch

Because $\Gamma(z)$ has simple poles precisely at $z \in \mathbb{Z}_{\le 0}$ and no zeros on $\mathbb{C}$, $\Gamma_{\mathbb{R}}(s) = \pi^{-s/2}\Gamma(s/2)$ has simple poles precisely at $s = 0, -2, -4, \dots$, and $\Gamma_{\mathbb{R}}(1 - s)$ has simple poles precisely at $s = 1, 3, 5, \dots$. Thus for $k \ge 1$, $s = 2k+1$ is a pole of $\Gamma_{\mathbb{R}}(1-s)$ and $s = -2k$ is a pole of $\Gamma_{\mathbb{R}}(s)$, violating criticality. Differentiating the unsymmetrized functional equation $\zeta(s) = 2^s \pi^{s-1} \sin(\pi s / 2)\,\Gamma(1 - s)\,\zeta(1 - s)$ at $s = -2k$ where $\sin(\pi s / 2) = 0$ and $\frac{d}{ds}\sin(\pi s/2)\big|_{s=-2k} = (-1)^k \pi/2$ yields $\zeta'(-2k) = 2^{-2k}\pi^{-2k-1}((-1)^k \pi/2)(2k)!\,\zeta(2k+1) = (-1)^k \frac{(2k)!}{2(2\pi)^{2k}}\zeta(2k+1)$. Because $\zeta(2k+1) > 1$, $\zeta'(-2k) \ne 0$, confirming a simple zero at $s = -2k$, consistent with $d_{2k+1}(\mathbb{Q}) = r_1 + r_2 = 1$ in Borel's theorem.

## Depends on

- [Critical integers of a pure motive](../deligne-and-beilinson-conjectures/critical-integers-of-a-motive.md)
- [Deligne periods and criticality for Tate motives](deligne-periods-of-tate-motives.md)
- [Borel's theorem on special values of Dedekind zeta functions](../dirichlet-and-borel-regulators/borel-theorem-on-dedekind-zeta-values.md)
- [Beilinson's conjectures for non-critical L-values](../deligne-and-beilinson-conjectures/beilinson-conjectures-for-non-critical-values.md)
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
