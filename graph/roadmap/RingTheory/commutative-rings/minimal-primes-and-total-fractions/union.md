# An elementwise test for the union of minimal primes over an ideal

Let $I$ be any ideal in a commutative semiring $R$ with identity. An element $x$ lies
in some prime minimal over $I$ exactly when there exists an element $y$ outside
$\sqrt I$ whose product with $x$ lies in $\sqrt I$. In set notation,

$$
\bigcup_{\mathfrak p\in\operatorname{Min}_R(I)}\mathfrak p
=\{x\in R:\exists y\notin\sqrt I,\ xy\in\sqrt I\}.
$$

If $I=R$, the union and the set on the right are empty. The condition uses the radical
on both sides of the membership test for $y$ and $xy$, even when $I$ is not radical.

## Sources

- The Stacks Project Authors, [Tag 00EW](https://stacks.math.columbia.edu/tag/00EW), part (3), the zero ideal in a reduced commutative ring, where the right side is the set of zero divisors; the source does not assert the formula for every ideal of a semiring; [pinned source](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L4559-L4585).
- Pinned formal statement: [Ideal.iUnion_minimalPrimes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Ideal/MinimalPrime/Localization.lean#L41 "Ideal.iUnion_minimalPrimes").
