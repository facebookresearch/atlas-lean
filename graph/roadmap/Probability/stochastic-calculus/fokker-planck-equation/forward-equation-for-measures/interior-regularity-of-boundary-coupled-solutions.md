# Interior regularity of boundary-coupled weak solutions

Let $F, G \colon [0, 1] \to \mathbb{R}$ be infinitely differentiable functions such that $F$ has simple zeros at $0$ and at $1$, $F(x) > 0$ for $0 < x < 1$, and $G(0) = G(1) = 0$, and let $\Psi$, $\Pi$ and $\Xi = \Pi / \Psi$ be as on [Boundary-coupled weak solution of a degenerate forward equation on the unit interval](boundary-coupled-weak-solution.md), so that $F(x) = x(1 - x)\Psi(x)$ and $G(x) = x(1 - x)\Pi(x)$. Let $\theta(x) = 1 / (\Psi(x)\, x(1 - x))$ for $0 < x < 1$, and let $(\varphi_j)_{j \ge 0}$ be a complete system of eigenfunctions, orthonormal in $L^2([0, 1], \theta(x) \, dx)$, of the singular Sturm–Liouville problem

$$-\varphi'' + \tfrac14 \bigl(2\Xi' + \Xi^2\bigr) \varphi = \lambda \, \theta \, \varphi \ \text{ on } (0, 1), \qquad \varphi(0) = \varphi(1) = 0,$$

with eigenvalues $\lambda_j$, and define $q_j$ on $(0, 1)$ by $e^{\frac12 \int_0^x \Xi(s) \, ds} \varphi_j(x) = x(1 - x)\Psi(x)\, q_j(x)$.

Let $p^0$ be a [positive Radon measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md) on $[0, 1]$, and let $p$ be a [boundary-coupled weak solution](boundary-coupled-weak-solution.md) of $\partial_t p = \partial_x^2(Fp) - \partial_x(Gp)$ on $(0, 1)$ with $p(0, \cdot) = p^0$. Let

$$q(t, x) = \sum_{j \ge 0} \hat q^0(j) \, q_j(x) \, e^{-\lambda_j t}, \qquad \hat q^0(j) = \int_{(0, 1)} e^{-\frac12 \int_0^x \Xi(s) \, ds} \, \varphi_j(x) \, p^0(dx),$$

for $t > 0$ and $0 < x < 1$. Then for every $t > 0$ the series converges for $0 < x < 1$, the function $q(t, \cdot)$ extends to a function in $C^\infty([0, 1])$, the map $t \mapsto q(t, \cdot)$ from $(0, \infty)$ to $C^\infty([0, 1])$ is infinitely differentiable, and, for almost every $t > 0$,

$$p(t)(B) = \int_B q(t, x) \, dx \quad \text{for every Borel set } B \subseteq (0, 1),$$

where $dx$ is [Lebesgue measure](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md).

## Depends on

- [Boundary-coupled weak solution of a degenerate forward equation on the unit interval](boundary-coupled-weak-solution.md)
- [Regular measure](../../../../MeasureTheory/measures/regular-measures/radon-measures/regular.md)
- [Lebesgue measure on the real line](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)

## Proof depends on

- [Boundary-coupled weak solution of a degenerate forward equation on the unit interval](boundary-coupled-weak-solution.md)

## Expansion

The source's proof applies the definition of a boundary-coupled weak solution to the test functions $\zeta(t) e^{-\frac12\int_0^x \Xi(s) \, ds} \tilde\varphi(x)$ with $\tilde\varphi$ supported in $(0, 1)$ and concludes with a Galerkin approximation, which it calls standard and does not write out (p. 496). It rests on results of the source's Section 2 that have no page:

1. Proposition 2.4 (p. 493): the initial value problem for the self-adjoint form (2.3) of the equation, with initial measure in $BM_+((0,1))$, has the solution (2.7), $\sum_{j \ge 0} \hat w^0(j) e^{-t\lambda_j} \varphi_j$, unique in $C^\infty(\mathbb R_+; C^\infty([0,1]))$; the source obtains it by adapting, with small changes, a result of M. E. Taylor, *Partial Differential Equations I*, Springer, 1996.
2. The spectral facts it uses: the Sturm–Liouville problem above is self-adjoint in $L^2([0, 1], \theta(x) \, dx)$ and its eigenfunctions form a complete system (p. 493), it is positive definite (Lemma 2.2, proved in Appendix A.1, p. 500), its eigenvalues satisfy $\lambda_j / j^2 \to K$ (p. 493, citing Coddington and Levinson and Pryce), and $\|\varphi_j\|_\infty \le C_1$ and $\|q_j\|_\infty \le C_2 \lambda_j^{3/4}$ (Lemma 2.3, proved in Appendix A.2, pp. 500–501, after Olver).

A good expansion gives each of these a page of its own from the source, or from the texts it cites.

## Sources

- F. A. C. C. Chalub and M. O. Souza, "A non-standard evolution problem arising in population genetics", *Communications in Mathematical Sciences* 7 (2009), no. 2, 489–502, <https://doi.org/10.4310/CMS.2009.v7.n2.a11>, read in the publisher's copy: Section 2, (2.2)–(2.5), Lemmas 2.2 and 2.3 and Proposition 2.4, pp. 492–493; Section 4, Proposition 4.2 and its proof, pp. 495–496; Appendix A, pp. 500–501.
