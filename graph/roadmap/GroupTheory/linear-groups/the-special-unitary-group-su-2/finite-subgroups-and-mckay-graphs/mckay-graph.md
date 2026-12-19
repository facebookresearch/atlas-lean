# McKay graph of a finite-group representation

Let $G$ be a finite group and $V$ a finite-dimensional complex representation of $G$. The **McKay graph** of $(G,V)$ is a directed multigraph whose vertices are the isomorphism classes of irreducible complex representations of $G$: each vertex carries an irreducible representation, the representations at distinct vertices are not isomorphic, and every irreducible complex representation of $G$ is isomorphic to the one at some vertex. For the representations $U$ and $W$ at two vertices, the number of arrows from $U$ to $W$ is the multiplicity of $W$ in $V\otimes U$, on which $G$ acts on both tensor factors, counted as the dimension of the space of $G$-equivariant [linear maps](../../../../Algebra/modules/linear-map.md) from $W$ to $V\otimes U$. When the arrow counts are symmetric, the undirected convention keeps them: for distinct vertices $U,W$, the number of edges between them is the number of arrows from $U$ to $W$.

## Sources

- A. Aizenbud and I. Entova-Aizenbud, [*McKay trees*](https://alco.centre-mersenne.org/item/10.5802/alco.270.pdf), Algebraic Combinatorics 6 (2023), §2.3, Definition 2.9, p. 518; see also §1.1, p. 513.
