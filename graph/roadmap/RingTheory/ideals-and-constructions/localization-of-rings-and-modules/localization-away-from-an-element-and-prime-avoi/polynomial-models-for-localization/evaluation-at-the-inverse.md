# Evaluating a quotient representative at the inverse

Let $R$ be a commutative ring with identity, let $r\in R$, and let $\iota:R\to S$ exhibit the commutative $R$-algebra $S$ as a localization at the powers of $r$. Write $\theta:R[U]/(rU-1)\xrightarrow{\sim}S$ for the canonical isomorphism and let $v$ denote the inverse of $\iota(r)$ in $S$. For every polynomial $p(U)=\sum_{j=0}^n a_jU^j$,

$$\theta([p])=\sum_{j=0}^n\iota(a_j)v^j.$$

The coefficients are mapped to $S$ before evaluation. This formula describes the image of the whole quotient class, not just the class of the variable.

## Sources

- J. S. Milne, [*A Primer of Commutative Algebra*](https://www.jmilne.org/math/xnotes/CA.pdf), v4.03 (23 March 2020), Proposition 5.3 and its proof, p. 19, for the explicit homomorphism on polynomial representatives of the one-relation quotient.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [IsLocalization.Away.mvPolynomialQuotientEquiv_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Localization.lean#L125 "IsLocalization.Away.mvPolynomialQuotientEquiv_apply").
