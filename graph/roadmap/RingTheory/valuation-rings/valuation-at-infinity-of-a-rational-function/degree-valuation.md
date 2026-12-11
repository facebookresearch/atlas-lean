# The degree valuation at infinity

Let $F$ be a field and $X$ an indeterminate. Write $u^n$ for the element labelled by $n$ in the multiplicative copy of $\mathbb Z$: $u^0=1$ and $u>1$. Adjoin an absorbing value $0$ smaller than all $u^n$. The **valuation at infinity** on $F(X)$ is the multiplicative valuation $w_\infty$ with values in this ordered set given by

$$
w_\infty(0)=0,\qquad
w_\infty(A/B)=u^{\deg A-\deg B}\quad(A,B\in F[X],\ A\ne0,\ B\ne0).
$$

## Depends on

- [Field](../../../Algebra/rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Sources

- Peter Stevenhagen, [*Local Fields*](https://websites.math.leidenuniv.nl/algebra/localfields.pdf), Universiteit Leiden, 2026 edition (PDF of 23 September 2026), Theorem 1.22 and its proof, p. 15, describe the equivalent real-valued normalization with $u=1/c$ for $0<c<1$. The declaration uses a multiplicative copy of the integers with zero rather than positive real values with zero.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [RatFunc.inftyValuation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/RatFunc/Valuation.lean#L83 "RatFunc.inftyValuation"). The construction uses decidable equality on the rational function field.
