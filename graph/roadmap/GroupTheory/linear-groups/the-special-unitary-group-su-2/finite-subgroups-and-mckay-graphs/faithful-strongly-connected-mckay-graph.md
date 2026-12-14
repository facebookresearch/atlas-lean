# Strong connectivity of the McKay graph of a faithful representation

Let $G$ be a finite group and $V$ a finite-dimensional complex representation of $G$, with representation homomorphism $\rho_V:G\to\mathrm{GL}(V)$. The representation $V$ is **faithful** if $\rho_V$ is injective. A directed graph is **strongly connected** if for every ordered pair of vertices $x,y$ there is a [directed walk](walk-length-tensor-power-multiplicity.md) from $x$ to $y$, allowing length zero.

If $V$ is faithful, the [McKay graph](mckay-graph.md) of $(G,V)$ is strongly connected.

## Depends on

- [McKay graph of a finite-group representation](mckay-graph.md)
- [Walk lengths and tensor-power multiplicities in a McKay graph](walk-length-tensor-power-multiplicity.md)

## Proof depends on

- [Walk lengths and tensor-power multiplicities in a McKay graph](walk-length-tensor-power-multiplicity.md)
- [The inner product of two characters is the dimension of the intertwiners](../../../characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-inner-product-is-the-dimension-of-intertwiners.md)
- [Multiplicity equals the dimension of the intertwining space](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md)
- Burnside's theorem, cited as XV.IV in Browne's proof: for faithful $V$, $\delta_1=\sum_l\mu_l\chi_V^l$ with finitely many coefficients $\mu_l\in\mathbb C$ and nonnegative integer exponents $l$, where $\chi_V$ is the character of $V$ and $\delta_1$ is the class function equal to $1$ at the identity of $G$ and $0$ elsewhere (Browne, §3, proof of Proposition 3.3, p. 6 in arXiv:2003.09502v1).
- Linearity of the character inner product and the character identities for tensor powers and tensor products (Browne, §3, proof of Proposition 3.3, p. 6 in arXiv:2003.09502v1).
- Nonvanishing of $\langle\delta_1\chi_U,\chi_W\rangle$ for irreducible complex representations $U,W$, where $\chi_U,\chi_W$ are their characters and $\langle\ ,\ \rangle$ is the character inner product (Browne, §3, proof of Proposition 3.3, p. 6 in arXiv:2003.09502v1).

## Expansion

Establish Burnside's theorem cited as XV.IV in the proof of Proposition 3.3: $\delta_1=\sum_l\mu_l\chi_V^l$ for faithful $V$, with finitely many complex coefficients and nonnegative integer exponents. Establish the character identities for tensor powers and tensor products used in that proof. Prove the nonvanishing of $\langle\delta_1\chi_U,\chi_W\rangle$ for each pair of irreducible complex representations $U,W$. Establish the occurrence of $W$ in $V^{\otimes l}\otimes U$ for some $l\ge 0$ using character inner products. Apply the walk-length characterization to each ordered pair of vertices.

## Sources

- H. Browne, [*Connectivity properties of McKay quivers*](https://arxiv.org/pdf/2003.09502v1), *Bull. Aust. Math. Soc.* 103 (2021), 182–194; §3, Proposition 3.3 and its proof, p. 6 in arXiv:2003.09502v1, including the citation to Burnside, XV.IV.
