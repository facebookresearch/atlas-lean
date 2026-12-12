# Finite families of radical ideals satisfy avoidance

In a commutative ring $R$ with $1\ne0$, let $K_1,\ldots,K_n$ be radical ideals. If an ideal $J$ is contained in their union, at least one $K_i$ contains $J$. Equivalently, if $J$ is contained in none of these ideals then $J$ contains an element outside all of them. It is the **covering** ideals $K_i$, not $J$, that must be radical.

## Depends on

- [Avoidance for a family of ideals](avoidance-property.md)
- [Radical of an ideal](../../../commutative-rings/products-and-powers-of-ideals/radical-of-ideal.md)

## Proof depends on

- [The radical of an ideal is the intersection of the prime ideals containing it](../../../commutative-rings/products-and-powers-of-ideals/radical-intersection-primes.md), for separating an element outside a radical ideal by a prime containing that ideal.

## Expansion

If $J$ is contained in none of the covering ideals, choose $x_i\in J\setminus K_i$. For each $i$ find a prime containing $K_i$ but not $x_i$. Apply ordinary finite prime avoidance to the enlarged covering ideals. A formal proof needs the finite choice of separating primes and the prime-avoidance step.

## Related results

- [Prime avoidance](https://github.com/facebookresearch/atlas-lean/blob/21e84019b94bc2888ccce1566dab4c22ae0c9b00/graph/roadmap/RingTheory/commutative-rings/prime-ideals-and-radicals/prime-avoidance.md), for the finite prime-ideal step, not an identification of radical ideals with primes.

## Sources

- A. Tarizadeh and J. Chen, [*Avoidance and absorbance*](https://arxiv.org/pdf/2006.12332v1), arXiv:2006.12332v1 (22 June 2020), §2, Theorem 2.2 and its proof, p. 3. Published in *Journal of Algebra* 582 (2021), 88–99.
