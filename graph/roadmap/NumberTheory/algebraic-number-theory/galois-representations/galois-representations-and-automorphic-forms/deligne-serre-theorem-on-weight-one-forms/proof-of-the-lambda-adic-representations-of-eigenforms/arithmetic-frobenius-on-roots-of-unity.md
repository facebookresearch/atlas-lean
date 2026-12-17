# An arithmetic Frobenius element raises roots of unity of order prime to p to the p-th power

Let $p$ be a prime, $m \ge 1$ an integer prime to $p$, and $\sigma \in \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ an
[arithmetic Frobenius element](../../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md)
at $p$ for some place of $\overline{\mathbb{Q}}$ above $p$. Then $\sigma(\zeta) = \zeta^p$ for every $\zeta \in \overline{\mathbb{Q}}$
with $\zeta^m = 1$.

Equivalently, the restriction of $\sigma$ to the cyclotomic field $\mathbb{Q}(\zeta_m)$, which is unramified at $p$, is the
Frobenius element at $p$ of $\mathbb{Q}(\zeta_m)/\mathbb{Q}$, the element sending $\zeta_m$ to $\zeta_m^p$.

Proof. Let $A$ be the valuation ring of the place, with maximal ideal $\mathfrak{m}_A$; then $\sigma(A) = A$ and
$\sigma$ induces $x \mapsto x^p$ on $A/\mathfrak{m}_A$. Roots of unity lie in $A$, so
$\sigma(\zeta) - \zeta^p \in \mathfrak{m}_A$. Suppose $\sigma(\zeta) \ne \zeta^p$. Then
$\eta = \sigma(\zeta)\, \zeta^{-p} \ne 1$ satisfies $\eta^m = 1$, so $\sum_{i < m} \eta^i = 0$ and
$m = \sum_{i < m} (1 - \eta^i)$ is a multiple of $1 - \eta$ in $A$. As $m$ is prime to $p$, it is a unit of $A$, so is
$1 - \eta$, and $\sigma(\zeta) - \zeta^p = -\zeta^p (1 - \eta)$ is a unit, not in $\mathfrak{m}_A$: a contradiction.

## Depends on

- [Frobenius conjugacy class](../../../../../../RingTheory/ramification/frobenius-elements/conjugacy-class-of-the-arithmetic-frobenius-at-a/arith-frob-conj-class.md), for the arithmetic Frobenius elements

## Proof depends on

This node has no prerequisites.

## Sources

- J. S. Milne, *Algebraic Number Theory*, course notes, version 3.08 (2020),
  <https://www.jmilne.org/math/CourseNotes/ANT.pdf>, Chapter 8, Example 8.18, p. 143 (the Frobenius element of
  $\mathbb{Q}(\zeta_n)/\mathbb{Q}$ at $p \nmid n$ is the element with $\sigma(\zeta_n) = \zeta_n^p$), with the defining
  conditions of the Frobenius element on p. 141.
- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §3.1 and footnote (1), pp. 512–513, for the arithmetic
  Frobenius element.
