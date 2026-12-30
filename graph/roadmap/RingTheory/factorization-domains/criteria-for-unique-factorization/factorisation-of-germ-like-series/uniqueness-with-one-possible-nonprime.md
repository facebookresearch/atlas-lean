# Uniqueness when at most one irreducible factor is not prime

Let $M$ be a commutative monoid with zero in which nonzero elements
can be cancelled: $cx=cy$ and $c\ne0$ imply $x=y$. Two elements are
associates if one is the other times a unit. Fix a nonzero $a\in M$ and
suppose

$$
a=u\prod_{i=1}^{r}p_i=v\prod_{j=1}^{s}b_j,
$$

where $u,v$ are units, $r,s$ are nonnegative integers, and every $p_i$
and $b_j$ is irreducible. Empty products are $1$. Assume at most one
index $i$ has $p_i$ not prime, counting repeated factors separately.
No primality assumption is made on the $b_j$.

Then $r=s$ and there is a permutation $\sigma$ of $\{1,\ldots,r\}$
such that $p_i$ and $b_{\sigma(i)}$ are associates for every $i$.
This is a criterion for the given element; it does not require a
factorisation hypothesis on other elements of $M$.

## Depends on

- [Irreducible elements in a monoid](../../../../Algebra/divisibility-and-gcd/irreducible-elements.md)
- [Prime elements in a commutative monoid with zero](../../../../Algebra/divisibility-and-gcd/prime-elements.md)
- [Unit: an element with a two-sided inverse](../../../../GroupTheory/semigroups-and-monoids/ring-unit.md)

## Proof depends on

None beyond the definitions and cancellation assumption above.

## Expansion

Separate the matching of a prime with an associate in the other list
from the final comparison when the first list has length zero or one.

## Sources

This criterion for one element is derived here from primality,
irreducibility and cancellation.
