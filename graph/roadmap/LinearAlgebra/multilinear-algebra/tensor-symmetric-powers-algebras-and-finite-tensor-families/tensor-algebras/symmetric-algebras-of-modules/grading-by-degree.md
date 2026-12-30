# The symmetric algebra is graded by degree

Let $R$ be a commutative semiring and $M$ an $R$-semimodule with commutative addition, and let $\iota:M\to\operatorname{Sym}_R(M)$ be the [canonical map](canonical-generator-map.md) into the [symmetric algebra](symmetric-algebra.md). For $d\ge0$ let $\operatorname{Sym}^d_R(M)$ be the $R$-subsemimodule of $\operatorname{Sym}_R(M)$ spanned by the products $\iota(m_1)\cdots\iota(m_d)$ with $m_1,\dots,m_d\in M$. For $d=0$ the only product is $1$.

Then $\operatorname{Sym}_R(M)$ is the direct sum of these subsemimodules: every element is, in exactly one way, a sum of elements $z_d\in\operatorname{Sym}^d_R(M)$, almost all of them zero. Moreover $1\in\operatorname{Sym}^0_R(M)$ and $\operatorname{Sym}^a_R(M)\cdot\operatorname{Sym}^b_R(M)\subseteq\operatorname{Sym}^{a+b}_R(M)$ for all $a,b\ge0$. So the symmetric algebra is a graded $R$-algebra.

## Depends on

- [The symmetric algebra of a semimodule](symmetric-algebra.md)
- [The canonical linear map into the symmetric algebra](canonical-generator-map.md)
- [Internal grading of a semiring](../../../../../RingTheory/local-rings/graduate-commutative-algebra/filtrations-and-hilbert-functions/internal-ring-grading.md), for graded rings

## Proof depends on

- [Extending a linear map out of the generators](universal-property.md), used for the generation by $\iota(M)$ and for a map into a polynomial ring that records the degree
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md), for two facts on coefficients: equal polynomials have equal coefficients (`Polynomial.ext_iff` in Mathlib), and the monomial $zX^d$ has the coefficient $z$ at $X^d$ and $0$ at every other power (`Polynomial.coeff_monomial`)

## Expansion

Compare the statement over a commutative ring with the accounts of the symmetric algebra by Bourbaki and in the Stacks Project cited below. A published account over a commutative semiring would settle the page in this generality.

## Sources

- N. Bourbaki, *Algebra I, Chapters 1–3*, Springer, 1989, Chapter III, §6, no. 1 (not read; unverified): background, for the symmetric algebra of a module over a commutative ring and its grading.
- The Stacks Project, *Commutative Algebra*, [Tag 00DM](https://stacks.math.columbia.edu/tag/00DM), §10.13: background, for the symmetric algebra of a module over a commutative ring.
- The statement in this form and its proof are derived here.
