# McKay graph of a finite-group representation

Let $G$ be a finite group and $V$ a finite-dimensional complex representation. The **McKay graph** of $(G,V)$ is a directed multigraph. Its vertices are the isomorphism classes of irreducible complex representations of $G$. For representatives $U$ and $W$, the number of arrows from $U$ to $W$ is the multiplicity of $W$ in $V\otimes U$, on which $G$ acts on both tensor factors. When the adjacency matrix is symmetric, the undirected convention keeps that matrix: for distinct vertices $U,W$, the number of edges between them is the number of arrows from $U$ to $W$.

## Depends on

- [Finite Quiver](../../../../AlgebraicGeometry/not-yet-classified/quiver-git/finite-quiver.md)
- [Irreducible representations into $\mathrm{GL}_n(\mathbb{C})$](../../../../RepresentationTheory/lie-and-topological-representations/groups-with-one-irreducible-representation-in-ea/is-irreducible-rep.md)
- [Multiplicity equals the dimension of the intertwining space](../../../../RepresentationTheory/finite-group-representations/schur-s-lemma-and-multiplicities/multiplicity-eq-finrank-intertwining-map.md)

## Sources

- A. Aizenbud and I. Entova-Aizenbud, [*McKay trees*](https://alco.centre-mersenne.org/item/10.5802/alco.270.pdf), Algebraic Combinatorics 6 (2023), §2.3, Definition 2.9, p. 518; see also §1.1, p. 513.
- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §6.1, Problem 6.1.6, p. 153, for the defining representation of a nontrivial finite subgroup of $\mathrm{SU}(2)$. Its $r_{ij}$ is the number of arrows from $V_j$ to $V_i$.
