# Hahn product orders add when the leading coefficients have nonzero product

Let $\Gamma$ be a linearly ordered additive commutative monoid in which translation preserves and reflects order. Let $R$ have a commutative additive monoid structure and a multiplication that distributes over addition on both sides and has absorbing zero; no unit, commutativity or associativity of multiplication is required. For Hahn series over $R$ with exponents in $\Gamma$, let $v$ be the least supported exponent, with $v(0)=\infty$.

Write $c(x)$ for the leading coefficient (zero for the zero series). If $c(x)c(y)\ne0$, then

$$v(xy)=v(x)+v(y).$$

The condition is on this product in $R$, in the indicated factor order. It does not require the entire coefficient system to be free of zero divisors.

## Sources

- Sonia L’Innocente and Vincenzo Mantova, [*Factorisation theorems for generalised power series*](https://arxiv.org/pdf/1710.07304v1), arXiv:1710.07304v1 (19 October 2017), §2.2, Definition 2.2.3 and Fact 2.2.4, p. 7, for order additivity for nonzero elements of a Hahn field. The hypothesis about a particular pair of coefficients in the presence of zero divisors comes from the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.orderTop_mul_of_ne_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Multiplication.lean#L519 "HahnSeries.orderTop_mul_of_ne_zero").
