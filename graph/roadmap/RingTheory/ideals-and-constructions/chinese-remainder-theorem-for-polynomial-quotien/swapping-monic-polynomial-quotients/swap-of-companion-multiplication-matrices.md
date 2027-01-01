# Swapping the multiplier and modulus in companion matrices

Let $R$ be an elementary divisor domain: a commutative integral domain over which every finite rectangular matrix has Smith normal form. Take monic $f,g\in R[t]$ and write $m=\deg f$ and $n=\deg g$, with $n\ge m$.

For a monic modulus $h$ of degree $d$, let $C_h$ represent multiplication by the class of $t$ on $R[t]/(h)$. Use row coordinates in descending powers: for $d>0$ let $\Lambda_d(t)=(t^{d-1},\ldots,t,1)^{\mathsf T}$, where the entries are the powers from $d-1$ down to zero. Writing $h(t)=t^d+\sum_{j=0}^{d-1}h_jt^j$, the first row of $C_h$ is $(-h_{d-1},\ldots,-h_0)$, the subdiagonal consists of ones, and all remaining entries are zero. Thus $C_h\Lambda_d(t)\equiv t\Lambda_d(t)\pmod h$. Evaluation of $a\in R[t]$ at $C_h$ gives the matrix for multiplication by $[a]$ on this quotient.

**Swap theorem.** There are matrices $U,V\in\mathrm{GL}_n(R)$ for which

$$
U\,f(C_g)\,V=I_{n-m}\oplus g(C_f).
$$

Here $\oplus$ places the two matrices on the diagonal with zero off-diagonal blocks. The identity block is absent when $m=n$. This is equivalence over $R$, not a requirement that $V=U^{-1}$.

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) supplies $R[t]$; the leading coefficient of each of the two moduli is $1$.
- [Quotient ring of a commutative ring by an ideal](../../../commutative-rings/ideals-and-ideal-operations/quotient-ring.md) applied to $(h)$ gives the module on which the multiplication acts. Division by monic $h$ yields a unique representative of degree less than $d$ (`Polynomial.div_modByMonic_unique`; v1, Theorem 2.3 and §2.3, pp. 4–5).
- [Smith normal form with a divisibility chain](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/smith-normal-form/exists-smith-normal-form-dvd-chain.md) describes the diagonal shape in the principal ideal domain case; here it is the elementary divisor domain hypothesis that supplies this form, with each diagonal entry dividing the next, by invertible row and column operations (v1, §§1–2.1, pp. 1–4).
- [Domain: a nontrivial ring in which nonzero elements can be cancelled](../../../../Algebra/rings-and-fields/domain.md) supplies the integral domain hypothesis on $R$.
- In $\mathrm{GL}_n(R)$ the determinant is a [unit](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md) of $R$ (`Matrix.isUnit_iff_isUnit_det`), so each side of the equivalence allows an independent invertible basis change (v1, §2.1, pp. 3–4).

## Proof depends on

- Proposition 2.4 identifies $a(C_h)$ uniquely from the congruence $X\Lambda_d(t)\equiv a(t)\Lambda_d(t)\pmod h$ for a constant $d\times d$ matrix $X$ (v1, p. 5).
- In Lemma 3.12, division of $t^{n-1}$ times the reduced multiplier by $g$ supplies a quotient whose Horner shifts record the corrections to the rows of the multiplication matrix (v1, pp. 10–11).
- For $n>m$ the authors pivot on a unit upper triangular block to split off $I_{n-m}$, using invertible block row and column operations as in [Inverse of an upper rectangular block unipotent](../../../../GroupTheory/linear-groups/stabilized-general-linear-groups-and-matrix-comm/upper-unit-inv.md) and [Inverse of a lower rectangular block unipotent](../../../../GroupTheory/linear-groups/stabilized-general-linear-groups-and-matrix-comm/lower-unit-inv.md), then identify the remaining block up to equivalence with $g(C_f)$; for $n=m$ they instead use the remainder $f-g$ and an invertible triangular change of coordinates (v1, proof of Theorem 3.11, pp. 11–12).

## Related results

- [Coprime resultants and multiplication on polynomial quotients](https://github.com/facebookresearch/atlas-lean/blob/d5fee7b18af8765deac8d3f2d85b1d313a8a4890/graph/roadmap/RingTheory/ideals-and-constructions/chinese-remainder-theorem-for-polynomial-quotien/coprime-resultants-and-multiplication-on-polynomial-quotients.md) splits a factored modulus under a condition on resultants; the swap theorem instead interchanges the two monic polynomials without a coprimality condition.

## Expansion

Formalize the two-sided matrix equivalence in Theorem 3.11 with the identity block on the smaller-matrix side.

## Sources

- Vanni Noferini and Gerald Williams, [*Smith forms of matrices in Companion Rings, with group theoretic and topological applications*](https://doi.org/10.1016/j.laa.2024.12.003), Linear Algebra Appl. 708 (2025), 372–404. Locators refer to [arXiv:2408.08662v1](https://arxiv.org/abs/2408.08662v1): elementary divisor domains and equivalence, pp. 2–4; quotient action, (2.1)–(2.2) and Proposition 2.4, pp. 4–5; Theorem 3.11 and Lemma 3.12, p. 10; proof of the swap theorem, pp. 11–12.
