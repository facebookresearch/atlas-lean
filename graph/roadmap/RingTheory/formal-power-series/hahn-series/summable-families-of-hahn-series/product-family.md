# A summable Hahn family indexed by pairs of factors

Let $R$ be a semiring with identity, and let $\Gamma$ be a partially ordered additive commutative monoid in which translations preserve and reflect the order: $u+w\le v+w$ if and only if $u\le v$. Given formally summable families $s$ on $I$ and $t$ on $J$ of Hahn series over $R$ with exponents in $\Gamma$, their **product family** is the formally summable family on $I\times J$ defined by

$$ (i,j)\longmapsto s_i t_j.$$

Each entry is a product of Hahn series. The first factor comes from $s$ and the second from $t$; multiplication in $R$ need not commute.

## Remarks

- [Formal summability of a family of Hahn series](summable-family.md)

## Sources

- Joris van der Hoeven, [*Operators on generalized power series*](https://www.texmacs.org/joris/noeth/noeth.pdf), author PDF dated 9 December 2008, §3.2, pp. 5–6, in particular the family in Proposition 8. The source uses multiplicative monomials and ring coefficients; the pinned construction uses additive exponents and semiring coefficients.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [HahnSeries.SummableFamily.mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/HahnSeries/Summable.lean#L549 "HahnSeries.SummableFamily.mul").
