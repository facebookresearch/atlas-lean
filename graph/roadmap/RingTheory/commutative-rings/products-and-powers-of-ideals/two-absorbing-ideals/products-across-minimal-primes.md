# Products across two distinct minimal primes over a two-absorbing ideal

In a commutative ring $R$ with $1\ne0$, let $I$ be a two-absorbing ideal. Suppose $P$ and $Q$ are distinct prime ideals minimal among those containing $I$. For $a\in P\setminus Q$ and $b\in Q\setminus P$, one has $ab\in I$.

## Depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../radical-intersection-primes.md), for the elementwise definition of a prime ideal.

## Proof depends on

- [The two-absorbing condition on an ideal](element-test.md)
- [Membership in the saturation](../../../ideals-and-constructions/localization-of-ideals-and-submodules/mem-localized-at.md)
- [Prime ideals of a localization correspond to the prime ideals disjoint from the inverted set](../../../ideals-and-constructions/localization-of-ideals-and-submodules/localization-prime-correspondence.md)

## Expansion

The proof needs the minimal-prime witness criterion of Lemma 2.2: an element of a minimal prime has a power that can be multiplied into $I$ by an element outside that prime. Obtain witnesses at $P$ and $Q$, then use their sum in the three-factor test. The generic localization correspondence alone does not supply that power witness.

## Related results

- [The radical of an ideal localized at a minimal prime over it](https://github.com/facebookresearch/atlas-lean/blob/69cd36c8d822d26689935d89a26b938f99672b34/graph/roadmap/RingTheory/commutative-rings/minimal-primes-and-total-fractions/localized-radical.md), for the localized radical behind the power witness.

## Sources

- A. Badawi, [*On 2-absorbing ideals of commutative rings*](https://doi.org/10.1017/S0004972700039344), *Bulletin of the Australian Mathematical Society* 75 (2007), 417–429, §2, proof of Theorem 2.3, p. 419, the product assertion for elements in the two set differences and its use of Lemma 2.2.
