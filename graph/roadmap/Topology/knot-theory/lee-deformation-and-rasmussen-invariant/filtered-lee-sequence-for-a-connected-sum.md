# Filtered Lee sequence for a connected sum

For smooth oriented knots $K_1,K_2$, let $K=K_1\mathbin{\#}K_2$ be their connected sum and write $H(J)=H_{\mathrm{Lee}}(J;\mathbb Q)$ with descending quantum filtration $F$. There is a short exact sequence of vector spaces

$$
0\longrightarrow H(K)\xrightarrow{p_*}H(K_1)\otimes_{\mathbb Q} H(K_2)\xrightarrow{\partial}H(K)\longrightarrow 0.
$$

Both $p_*$ and $\partial$ send $F^j$ into $F^{j-1}$ for every integer $j$. On the middle term $F^j$ is the sum of $F^a H(K_1)\otimes F^b H(K_2)$ over $a+b=j$.

## Depends on

- [Parametrized knot](../knots-links-and-ambient-isotopy/parametrized-knot.md)
- [Connected sum of oriented knots](../knots-links-and-ambient-isotopy/connected-sum-of-oriented-knots.md)
- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)

## Proof depends on

- [Skein sequence of filtered Lee complexes at a positive crossing](skein-sequence-of-lee-complexes.md), for a diagram of $K$ with one crossing between the two summands
- [Smooth ambient isotopy of Euclidean 3-space](../knots-links-and-ambient-isotopy/ambient-isotopy.md), for the half-twist that produces this diagram
- [Oriented link diagram, crossing sign, and writhe](../combinatorial-link-polynomials/oriented-link-diagram-and-crossing-sign.md), for the sign of the crossing
- [Kauffman smoothing states of a link diagram](../combinatorial-link-polynomials/kauffman-smoothing-states.md), for its two smoothings
- [Filtered Lee homology of a disjoint union](lee-homology-of-a-disjoint-union.md), for the middle term
- [Reversing a summand of a connected sum does not change the Lee complex](lee-complex-with-a-reversed-summand.md), for the last term
- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)
- [Lee's theorem on the dimension and canonical basis of Lee homology](lee-homology-dimension-and-basis-theorem.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Sources

- J. Rasmussen, [*Khovanov homology and the slice genus*](https://doi.org/10.1007/s00222-010-0275-6), Invent. Math. 182 (2010), 419–447, [author version](https://arxiv.org/pdf/math/0402131v1#page=7), §3.1, Figure 3 and Lemma 3.8, pp. 7–8; §3.2, proof of Proposition 3.11, p. 9, for the use of the tensor filtration.
