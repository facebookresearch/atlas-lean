# Strong connectivity of the McKay graph of a faithful representation

Let $G$ be a finite [group](../../../group-basics/group.md) and $V$ a finite-dimensional complex representation of $G$, with representation homomorphism $\rho_V:G\to\mathrm{GL}(V)$. The representation $V$ is **faithful** if $\rho_V$ is injective. A directed graph is **strongly connected** if for every ordered pair of vertices $x,y$ there is a directed walk (a sequence of vertices with a directed edge from each to the next, allowing length zero) from $x$ to $y$.

If $V$ is faithful, the [McKay graph](mckay-graph.md) of $(G,V)$ is strongly connected.

## Depends on

- [Group](../../../group-basics/group.md)
- [McKay graph of a finite-group representation](mckay-graph.md)

## Proof depends on

- [Walk lengths and tensor-power multiplicities in a McKay graph](walk-length-tensor-power-multiplicity.md)
- [The inner product of two characters is the dimension of the intertwiners](../../../characters-of-finite-groups/induced-characters-and-frobenius-schur-indicator/character-inner-product-is-the-dimension-of-intertwiners.md)
- [Multiplicity equals the dimension of the intertwining space](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md)
- [Class function](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/is-class-fun.md)

## Expansion

- Define finite-dimensional complex representation of a finite group (used without definition in Browne 2021, §2).
- Prove that for a faithful finite-dimensional complex representation $V$ of a finite group $G$, the [class function](../../../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/is-class-fun.md) $\delta_1$ equal to $1$ at $1\in G$ and $0$ elsewhere satisfies $\delta_1=\sum_l\mu_l\chi_V^l$ for finitely many $\mu_l\in\mathbb C$ and nonnegative integers $l$ (Burnside, XV.IV, cited in Browne 2021, §3, proof of Proposition 3.3).

## Sources

- H. Browne, [*Connectivity properties of McKay quivers*](https://arxiv.org/pdf/2003.09502v1), *Bull. Aust. Math. Soc.* 103 (2021), 182–194; §3, Proposition 3.3 and its proof, p. 6 in arXiv:2003.09502v1, including the citation to Burnside, XV.IV.
