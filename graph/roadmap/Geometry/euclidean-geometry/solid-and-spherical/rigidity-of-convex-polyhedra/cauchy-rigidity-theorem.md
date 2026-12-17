# Cauchy's rigidity theorem

Let $P, P' \subset \mathbb{R}^3$ be convex polytopes with nonempty interior, and let $v \mapsto v'$ be a bijection from the vertices of $P$ to those of $P'$ such that a set of vertices is the vertex set of a face of $P$ exactly when the corresponding set is the vertex set of a face of $P'$ (so $P$ and $P'$ are combinatorially equivalent). Suppose that each two-dimensional face $F$ of $P$ is congruent to the corresponding face $F'$ of $P'$ by an isometry taking every vertex $v$ of $F$ to $v'$. Then there is an isometry $g$ of $\mathbb{R}^3$ with $g(v) = v'$ for every vertex $v$ of $P$; in particular $g(P) = P'$.

The isometry may reverse orientation: a convex polytope and its mirror image have congruent corresponding faces. Convexity of both polytopes is necessary, as flexible and non-unique nonconvex polyhedra show.

## Depends on

- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md): the faces of $P$ and $P'$ and their vertex sets.

## Proof depends on

- [Sign changes of dihedral angles at a vertex](vertex-sign-changes-lemma.md): with equal faces, every vertex has all dihedral labels $0$ or at least four sign changes.
- [Sign counting lemma for plane graphs](sign-counting-lemma.md): all labels are $0$, so corresponding dihedral angles are equal.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- The graph of a three-dimensional convex polytope has a straight-line plane drawing (a Schlegel diagram) whose faces correspond to the two-dimensional faces of the polytope, and in which the angular order of the edges around each vertex is their cyclic order on the boundary of the polytope, up to a reversal common to all vertices.
- Two combinatorially equivalent convex polytopes in $\mathbb{R}^3$ whose corresponding faces are congruent, compatibly with the vertex bijection, and whose corresponding dihedral angles are equal are congruent by an isometry extending the vertex bijection.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, Theorem 26.1 (Cauchy theorem), with the traditional proof of §26.3 from Lemmas 26.4 and 26.5; "equal polytopes" there means that one can be moved into the other, and the proof concludes from equal faces and equal dihedral angles.
- Wikipedia, *Cauchy's theorem (geometry)*, revision 1376647485 (25 September 2026).
