# Testing a norm equality after inverting non-zero-divisors

Let $R$ be a commutative ring with identity and $S$ a commutative $R$-algebra that is finite and free as an $R$-module. Let $U$ be a multiplicative subset of $R$ consisting of non-zero-divisors: for each $u\in U$ and $x\in R$, the equality $ux=0$ implies $x=0$. Write $\lambda:R\to R_U$ for localization at $U$ and $\sigma:S\to S_U$ for localization at its image in $S$. View $S_U$ as an $R_U$-algebra by the induced map.

For every $a\in S$ and $c\in R$,

$$N_{S/R}(a)=c\quad\Longleftrightarrow\quad N_{S_U/R_U}\bigl(\sigma(a)\bigr)=\lambda(c).$$

The norm is the determinant of multiplication by the indicated element. The condition on denominators is in $R$; merely asking that they be nonzero is not the stated hypothesis.

## Sources

- J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), v3.08 (19 July 2020), Chapter 2, p. 31, for the multiplication matrix (transposed relative to the column convention here) and its determinant in a finite free ring extension. The localization statement is the pinned theorem below.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Algebra.norm_eq_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Localization/NormTrace.lean#L72 "Algebra.norm_eq_iff").
