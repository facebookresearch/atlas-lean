# Products and unit rescaling of prepared series

Let $I$ be an ideal of a commutative ring $A$ with identity. If $g=Pu$ and $h=Qv$ in $A[[X]]$ are Weierstrass factorizations at $I$, with $P,Q\in A[X]$ distinguished at $I$ (monic, with every coefficient below the leading term in $I$) and $u,v$ units of $A[[X]]$, then $gh=(PQ)(uv)$ is again a Weierstrass factorization at $I$. No properness of $I$, locality or completeness of $A$ is assumed.

## Idea

Once two series have been written as distinguished polynomials times units, their factorizations can be multiplied. A unit from the coefficient ring can instead be absorbed into the unit series without changing the polynomial. For given factorizations these rules make sense at any ideal; over a complete local ring, where the factors are unique, they describe the canonical factors of series whose reductions are nonzero. The factors are those of [polynomials distinguished at an ideal](../distinguished-polynomial.md) and of [formal Weierstrass preparation over a complete local ring](../preparation.md), and the canonical statements rest on the [uniqueness of prepared factors over a separated local ring](../preparation-uniqueness.md).

## Statements

- [Multiplying Weierstrass factorizations at the same ideal](multiplying-given-factorizations.md)
- [A coefficient unit rescales a given Weierstrass factorization](rescaling-a-given-factorization.md)
- [The distinguished polynomial of a product](distinguished-factor-of-a-product.md): canonical factors of a product.
- [The unit series of a product](unit-factor-of-a-product.md): canonical factors of a product.
- [Coefficient rescaling preserves the distinguished polynomial](distinguished-factor-after-rescaling.md): canonical factors after coefficient rescaling.
- [Coefficient rescaling multiplies the unit series](unit-factor-after-rescaling.md): canonical factors after coefficient rescaling.

## Sources

- Jesse Elliott, [*Factoring formal power series over principal ideal domains*](https://arxiv.org/pdf/1107.4860v4), arXiv:1107.4860v4, Lemma 7.3(1), pp. 19–20, for the two product formulas in the domain-completion setting of that lemma.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [operations on given factorizations](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L695-L704) and [canonical factors under multiplication and coefficient rescaling](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/WeierstrassPreparation.lean#L855-L897).
