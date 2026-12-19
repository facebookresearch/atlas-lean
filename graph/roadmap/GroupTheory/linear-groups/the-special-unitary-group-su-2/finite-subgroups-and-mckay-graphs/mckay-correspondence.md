# The McKay correspondence for finite subgroups of SU(2)

Let $G\ne\{1\}$ be a finite subgroup of $\mathrm{SU}(2)$, and let $V=\mathbb C^2$ carry the action given by this inclusion. The undirected McKay graph of $(G,V)$ is the affine Dynkin diagram in the corresponding row of the table. The trivial representation labels the affine vertex.

| Subgroup $G$ | Diagram |
|---|---|
| Cyclic of order $m\ge2$ | $\widetilde A_{m-1}$ |
| Binary dihedral of order $4m$, $m\ge2$ | $\widetilde D_{m+2}$ |
| Binary tetrahedral | $\widetilde E_6$ |
| Binary octahedral | $\widetilde E_7$ |
| Binary icosahedral | $\widetilde E_8$ |

For the cyclic group of order two, $\widetilde A_1$ has two vertices joined by two edges.

## Depends on

- [Finite subgroups of SU(2) and the binary lifts of rotation groups](classification.md)
- [McKay graph of a finite-group representation](mckay-graph.md)
- [Symmetry of McKay multiplicities for SU(2) subgroups](symmetric-mckay-multiplicities.md)
- [Simply laced affine Dynkin diagrams via the adjacency form](affine-dynkin-diagram.md)

## Proof depends on

- [Connectedness of the McKay graph of an SU(2) subgroup](connected-mckay-graph.md)
- [The dimension vector of the McKay graph has eigenvalue two](dimension-eigenvector.md)
- [Smith's classification of simple graphs of spectral radius two](smith-spectral-radius-two-classification.md)

## Expansion


Use the dimension vector to establish spectral radius two, then apply Smith's classification once connectedness and simplicity have been established. The subgroup of order two requires a separate argument because its graph has a double edge. The spectral classification gives the possible underlying diagrams; the proof must still identify the diagram for each subgroup and show that the trivial representation marks the affine vertex.

## Sources

- A. Aizenbud and I. Entova-Aizenbud, [*McKay trees*](https://alco.centre-mersenne.org/item/10.5802/alco.270.pdf), Algebraic Combinatorics 6 (2023), §3.1, Theorem 3.3 and its table, pp. 522–523.
- G. Benkart, *Poincaré Series for Tensor Invariants and the McKay Correspondence*, arXiv:1407.3997v2, §1, (1.3) and preceding paragraph, p. 4.
- R. Suter, [*Quantum affine Cartan matrices, Poincaré series of binary polyhedral groups, and reflection representations*](https://arxiv.org/pdf/math/0503542v1), arXiv:math/0503542v1, §2, Corollary 2.1 and the convention after (2.1), p. 2 (multiplicity two for the group of order two).
- B. Kostant, [*The McKay correspondence, the Coxeter element and representation theory*](https://www.numdam.org/item/AST_1985__S131__209_0.pdf), *Astérisque*, hors série (1985), §2.1, pp. 214–215, and Theorem 2.5, p. 217, for the trivial representation at the affine vertex.
- W. Crawley-Boevey, [*Lectures on Representations of Quivers*](https://www.math.uni-bielefeld.de/~wcrawley/quivlecs.pdf), §4, classification (2), p. 16, for the double edge of $\widetilde A_1$.
