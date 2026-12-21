# Filtered Lee sequence for a connected sum

For smooth oriented knots $K_1,K_2$, let $K=K_1\mathbin{\#}K_2$ be their connected sum and write $H(J)=H_{\mathrm{Lee}}(J;\mathbb Q)$ with descending quantum filtration $F$. There is a short exact sequence of vector spaces

$$
0\longrightarrow H(K)\xrightarrow{p_*}H(K_1)\otimes_{\mathbb Q} H(K_2)\xrightarrow{\partial}H(K)\longrightarrow 0.
$$

Both $p_*$ and $\partial$ send $F^j$ into $F^{j-1}$ for every integer $j$. On the middle term $F^j$ is the sum of $F^a H(K_1)\otimes F^b H(K_2)$ over $a+b=j$.

## Depends on

- [Parametrized knot](../knots-links-and-ambient-isotopy/parametrized-knot.md)
- [Lee's filtered cochain complex and filtered homotopy invariance](lee-filtered-chain-complex.md)

## Proof depends on

- [Lee's theorem on the dimension and canonical basis of Lee homology](lee-homology-dimension-and-basis-theorem.md)
- [Cube of resolutions and merge/split edge maps](../khovanov-homology/cube-of-resolutions-and-edge-maps.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../CategoryTheory/homological-algebra/complexes-and-homology/homology-sequences-and-functoriality/long-exact-homology-sequence.md)

## Expansion

Separate the crossing resolution sequence for the diagram in Figure 3, the filtered tensor identification for the disjoint union and the filtration shifts of the projection and connecting map.

## Sources

- J. Rasmussen, [*Khovanov homology and the slice genus*](https://doi.org/10.1007/s00222-010-0275-6), Invent. Math. 182 (2010), 419–447, [author version](https://arxiv.org/pdf/math/0402131v1#page=7), §3.1, Figure 3 and Lemma 3.8, pp. 7–8; §3.2, proof of Proposition 3.11, p. 9, for the use of the tensor filtration.
