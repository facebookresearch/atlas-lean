# The sum of pairwise Hahn products equals the product of formal sums

Let $R$ be a semiring with identity, and let $\Gamma$ be a partially ordered additive commutative monoid in which translations preserve and reflect the order: $u+w\le v+w$ if and only if $u\le v$. For formally summable Hahn families $(s_i)_{i\in I}$ and $(t_j)_{j\in J}$ over $R$ with exponents in $\Gamma$, one has

$$
\sum_{(i,j)\in I\times J}s_i t_j
=\Bigl(\sum_{i\in I}s_i\Bigr)\Bigl(\sum_{j\in J}t_j\Bigr).
$$

The left sum includes every ordered pair, not just matching indices when $I=J$. Both sides keep the factors in the indicated order.

## Remarks

- [A summable Hahn family indexed by pairs of factors](product-family.md)
- [The formal sum from its coefficient slices](formal-sum.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §3.2, Proposition 8, p. 6, for rings with possibly noncommutative multiplication. The pinned statement does not require additive inverses in the coefficient semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.hsum_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L566 "HahnSeries.SummableFamily.hsum_mul").
