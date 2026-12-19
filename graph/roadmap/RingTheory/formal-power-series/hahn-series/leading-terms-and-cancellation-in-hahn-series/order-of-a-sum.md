# A Hahn sum cannot start below both summands

Let $\Gamma$ be a linearly ordered set and let $R$ be an additive monoid, not necessarily commutative. For a Hahn series $x$ with exponents in $\Gamma$ and coefficients in $R$, write $v(x)$ for its least supported exponent when $x\ne0$, and set $v(0)=\infty$ above every exponent.

For any two such series $x,y$,

$$\min\{v(x),v(y)\}\le v(x+y).$$

Addition in the coefficients is taken in the displayed order. The inequality allows a zero sum and is not an equality assertion.

## Sources

- Sonia L’Innocente and Vincenzo Mantova, [*Factorisation theorems for generalised power series*](https://arxiv.org/pdf/1710.07304v1), arXiv:1710.07304v1 (19 October 2017), §2.2, Definition 2.2.3 and Fact 2.2.4, p. 7, for the lower bound in a Hahn field with ordered abelian group of exponents when the orders in the source are defined. Arbitrary additive monoids and the top convention are not its stated setting.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.min_orderTop_le_orderTop_add](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Addition.lean#L194 "HahnSeries.min_orderTop_le_orderTop_add").
