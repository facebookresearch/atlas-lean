# Walk lengths and tensor-power multiplicities in a McKay graph

Let $G$ be a finite group, $V$ a finite-dimensional complex representation of $G$, and $U,W$ [irreducible complex representations](../../../../RepresentationTheory/lie-and-topological-representations/groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md) of $G$. Let $L$ be an integer with $L\ge 0$. In the [McKay graph](mckay-graph.md) of $(G,V)$, vertices are isomorphism classes of irreducible complex representations. A **directed walk of length $L$** is a sequence of $L$ arrows, each ending at the initial vertex of the next; vertices and arrows may repeat. A walk of length zero has no arrows and has the same initial and final vertex. Write $V^{\otimes L}$ for the $L$-fold tensor power, with $V^{\otimes 0}$ the trivial one-dimensional representation. The group acts on all tensor factors. Write $[X:W]$ for the [multiplicity](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md) of $W$ in a finite-dimensional complex representation $X$ of $G$.

There is a directed walk of length $L$ from the vertex represented by $U$ to the vertex represented by $W$ if and only if

$$
[V^{\otimes L}\otimes U:W]\ge 1.
$$

## Depends on

- [McKay graph of a finite-group representation](mckay-graph.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../../../../RepresentationTheory/lie-and-topological-representations/groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md)
- [Multiplicity equals the dimension of the intertwining space](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md)

## Proof depends on

- Induction on the walk length, including the length-zero case (Browne, §3, Lemma 3.2, p. 6 in arXiv:2003.09502v1).
- [Maschke's theorem](../../../../RepresentationTheory/finite-group-representations/maschke-decomposition.md) (for decomposition into irreducible representations in Browne, §3, proof of Lemma 3.2, p. 6 in arXiv:2003.09502v1).

## Expansion

Prove the length-zero case. Prove the induction step using the penultimate vertex of a directed walk and the decomposition of $V^{\otimes(L-1)}\otimes U$ into irreducible representations.

## Sources

- H. Browne, [*Connectivity properties of McKay quivers*](https://arxiv.org/pdf/2003.09502v1), *Bull. Aust. Math. Soc.* 103 (2021), 182–194; §3, Lemma 3.2 and its proof, p. 6 in arXiv:2003.09502v1.
