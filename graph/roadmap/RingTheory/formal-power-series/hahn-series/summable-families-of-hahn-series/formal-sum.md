# The formal sum from its coefficient slices

Let $\Gamma$ be partially ordered and let $A$ be a commutative additive monoid. For a formally summable family $(f_i)_{i\in I}$ of Hahn series over these data, its **formal sum** is the Hahn series $H$ with the following coefficient at each $\gamma\in\Gamma$:

$$
H_\gamma=\sum_{i\in I_\gamma}(f_i)_\gamma,\qquad I_\gamma=\{i\in I:(f_i)_\gamma\ne0\}.
$$

Each sum displayed on the right is finite, even if $I$ is infinite. An empty coefficient slice contributes the additive identity.

## Remarks

- [Formal summability of a family of Hahn series](summable-family.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §3.1, p. 4, (2), for the sum over an additive group; the pinned construction takes finite coefficient sums in a commutative additive monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.hsum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L185 "HahnSeries.SummableFamily.hsum").
