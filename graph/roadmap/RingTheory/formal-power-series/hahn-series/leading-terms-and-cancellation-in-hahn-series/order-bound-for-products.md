# A lower bound for the order of a Hahn product

Let $\Gamma$ be a linearly ordered additive commutative monoid in which translation preserves and reflects order. Let $R$ have a commutative additive monoid structure and a multiplication that distributes over addition on both sides and has absorbing zero; no unit, commutativity or associativity of multiplication is required. For Hahn series over $R$ with exponents in $\Gamma$, let $v$ be the least supported exponent, with $v(0)=\infty$.

For every $x,y$,

$$v(x)+v(y)\le v(xy).$$

Here $\infty+g=g+\infty=\infty$ for every extended exponent $g$. The bound does not require a nonzero product of the leading coefficients.

## Sources

- Sonia L’Innocente and Vincenzo Mantova, [*Factorisation theorems for generalised power series*](https://arxiv.org/pdf/1710.07304v1), arXiv:1710.07304v1 (19 October 2017), §2.2, Definition 2.2.1 and Fact 2.2.4, p. 7, for convolution and the product **equality** for nonzero Hahn series over a field with ordered abelian exponents. The lower bound allowing coefficient zero divisors is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.orderTop_add_le_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Multiplication.lean#L540 "HahnSeries.orderTop_add_le_mul").
