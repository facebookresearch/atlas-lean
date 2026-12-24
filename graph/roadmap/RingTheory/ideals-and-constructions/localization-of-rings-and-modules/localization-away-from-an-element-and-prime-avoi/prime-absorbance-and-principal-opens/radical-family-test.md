# Prime absorbance tested on intersections of radical ideals

Let $R$ be a commutative ring with $1\ne0$. It has prime absorbance if and only if the following condition holds for every prime $\mathfrak p$ and every family of radical ideals $(J_i)_{i\in I}$: if $\bigcap_i J_i\subseteq\mathfrak p$, then $J_i\subseteq\mathfrak p$ for some $i$. No finite generation or finiteness of the family is assumed here. The receiving ideal must still be prime.

## Depends on

- [Prime absorbance for arbitrary families](absorbing-prime-intersections.md)
- [Radical of an ideal](../../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)
- [Prime ideal of a commutative ring](../../../../commutative-rings/ideals-and-ideal-operations/prime-ideals-and-radicals/prime-ideal.md)

## Proof depends on

- [When the primes below each prime form a principal open](principal-open-generizations.md)
- [The radical of an ideal is the intersection of the prime ideals containing it](../../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-intersection-primes.md)
- [Radical of an ideal](../../../../commutative-rings/ideals-and-ideal-operations/products-and-powers-of-ideals/radical-of-ideal.md)

## Expansion

Choose $f$ specifying the primes below $\mathfrak p$. Since $f$ is outside $\mathfrak p$, it is outside at least one member of the given intersection. Separate it from that radical ideal by a prime containing the ideal, then use the principal open to show that this prime lies below $\mathfrak p$. The reverse implication uses that prime ideals are radical.

## Related results

- [Avoidance for families of radical ideals](https://github.com/facebookresearch/atlas-lean/blob/93c65f7eb0a203c915327c7267cffb6c193484fc/graph/roadmap/RingTheory/ideals-and-constructions/localization-away-from-an-element-and-prime-avoi/avoidance-for-families-of-radical-ideals/README.md), for avoidance of a union, a different condition.

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), arXiv:2006.12332v1 (22 June 2020), §4, Theorem 4.2(i), (ii) and (vii), pp. 6–7, proof of (ii) ⇒ (vii) and (vii) ⇒ (i). Published in *Journal of Algebra* 582 (2021), 88–99.
