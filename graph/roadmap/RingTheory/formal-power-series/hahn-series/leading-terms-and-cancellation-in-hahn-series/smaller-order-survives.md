# A strictly smaller first order survives Hahn addition

Let $\Gamma$ be a linearly ordered set and let $R$ be an additive monoid, not necessarily commutative. For a Hahn series $x$ with exponents in $\Gamma$ and coefficients in $R$, write $v(x)$ for its least supported exponent when $x\ne0$, and set $v(0)=\infty$ above every exponent.

If $v(x)<v(y)$, then $v(x+y)=v(x)$. In particular the hypothesis allows $y=0$ when $x\ne0$; it excludes a tie between the initial exponents. No additive inverses are assumed.

## Sources

- Sonia L’Innocente and Vincenzo Mantova, [*Factorisation theorems for generalised power series*](https://arxiv.org/pdf/1710.07304v1), arXiv:1710.07304v1 (19 October 2017), §2.2, Definitions 2.2.1 and 2.2.3, p. 7, for coefficientwise addition and the least supported exponent in the Hahn field. The strict-order equality for additive monoid coefficients is the pinned result, not a separately stated clause of Fact 2.2.4.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.orderTop_add_eq_left](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Addition.lean#L210 "HahnSeries.orderTop_add_eq_left").
