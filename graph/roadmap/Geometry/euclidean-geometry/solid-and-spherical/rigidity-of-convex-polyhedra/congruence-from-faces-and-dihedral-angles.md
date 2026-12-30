# Congruence from faces and dihedral angles

Let $P,Q \subset \mathbb{R}^3$ be convex polytopes with nonempty interior. Let $f$ be a bijection from the vertices of $P$ to those of $Q$ that carries the family of vertex sets of faces of $P$ onto that of $Q$. Suppose that:

- For each two-dimensional face $F$ of $P$ there is an isometry from $F$ onto the corresponding face of $Q$ that agrees with $f$ on every vertex of $F$.
- At each edge of $P$ the interior dihedral angle between the two incident faces equals the interior dihedral angle at the corresponding edge of $Q$.

Then there is an isometry $g$ of $\mathbb{R}^3$ with $g(v)=f(v)$ for every vertex $v$ of $P$ and $g(P)=Q$. The isometry need not preserve orientation.

## Depends on

- [Convex polytope](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/convex-polytope.md): the polytopes $P$ and $Q$.
- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md): the edges and incident two-dimensional faces.
- [Face lattice of a polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/face-lattice.md): the combinatorial equivalence induced by $f$.
- [Rigid motions](../../../discrete-geometry/part-01/platonic-solids-and-regular-polytopes/isom.md): the ambient isometry $g$.

## Proof depends on

- [Distance-preserving maps on spanning sets extend to isometries](../../isometries-and-symmetry/extension-of-isometries/exists-unique-eq-on-of-affine-span-eq-to.md): to match the vertices of one face together with the point one unit along its inward normal from a chosen vertex.

## Expansion

Specify and link the unique placement of a congruent labelled neighbour across an edge when the first face, its inward side and the dihedral angle are fixed. Also link the connectedness of the graph in which two-dimensional faces are adjacent when they share an edge.

## Sources

- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), lecture notes, 20 April 2010, §26.3, pp. 251–252, last paragraph of the proof of Theorem 26.1, and §26.5, p. 253, observation immediately after Theorem 26.8 (determination by faces and dihedral angles). For the fixed correspondence see §26.1, p. 249, opening paragraph, and §26.4, p. 252, discussion after Theorem 26.6; §19.3, p. 180, applies the rigid motion to a prescribed relabelling of the icosahedron.
