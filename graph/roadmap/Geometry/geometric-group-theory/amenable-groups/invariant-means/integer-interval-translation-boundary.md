# Translation boundary of a symmetric integer interval

For $n\in\mathbb N$, let $I_n=\{-n,\ldots,n\}\subseteq\mathbb Z$, so $I_0=\{0\}$. For $k\in\mathbb Z$ write $I_n+k=\{x+k:x\in I_n\}$. Write $\triangle$ for symmetric difference and $|A|$ for the cardinality of a finite set $A$.

The boundary count and its ratio to the size of the interval are

$$
|(I_n+k)\mathbin{\triangle} I_n|=2\min\{|k|,2n+1\},\qquad
\frac{|(I_n+k)\mathbin{\triangle} I_n|}{|I_n|}=\frac{2\min\{|k|,2n+1\}}{2n+1}.
$$

The ratio is zero for $k=0$. For $|k|\ge 2n+1$ the two intervals are disjoint and the ratio is $2$.

## Depends on

- [Right Følner sequences](../folner-sequences/right-folner-sequences.md), for the right translation and boundary ratio in additive notation.

## Proof depends on

- [Enumerating a closed integer interval by translation](../../../../Order/intervals-and-graded-orders/finitary-intervals/enumerating-a-closed-integer-interval-by-transla/enumerating-a-closed-integer-interval-by-transla.md), for the size of the interval and its overlap with the translate.
- [Symmetric differences and one-sided boundary ratios](../folner-sequences/boundary-ratio-eq-two-mul.md), `RightFolner.boundaryRatio_eq_two_mul`, for the factor of two.

## Expansion

Separate the count of the intersection of two translated intervals, including an empty intersection, from the conversion of the one-sided loss to the symmetric difference.

## Sources

The exact boundary count and ratio are derived here.

- ATLAS, `RightFolner.translate` and `RightFolner.boundaryRatio` in `library/MathlibExt/GroupTheory/RightFolnerSequence.lean`, lines 39–63, for the right-translation convention.
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `Finset.map_add_right_Icc` in `Mathlib/Algebra/Order/Interval/Finset/Basic.lean`, lines 36–39, `Int.card_Icc` in `Mathlib/Data/Int/Interval.lean`, line 99, and `Finset.card_sdiff` in `Mathlib/Data/Finset/Card.lean`, lines 603–604, for translation and the finite-set counting rules.
