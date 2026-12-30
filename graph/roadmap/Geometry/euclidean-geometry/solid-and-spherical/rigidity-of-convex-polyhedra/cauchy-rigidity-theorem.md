# Cauchy's rigidity theorem

Let $P, P' \subset \mathbb{R}^3$ be convex polytopes with nonempty interior, and let $v \mapsto v'$ be a bijection from the vertices of $P$ to those of $P'$ such that a set of vertices is the vertex set of a face of $P$ exactly when the corresponding set is the vertex set of a face of $P'$ (so $P$ and $P'$ are combinatorially equivalent). Suppose that each two-dimensional face $F$ of $P$ is congruent to the corresponding face $F'$ of $P'$ by an isometry taking every vertex $v$ of $F$ to $v'$. Then there is an isometry $g$ of $\mathbb{R}^3$ with $g(v) = v'$ for every vertex $v$ of $P$; in particular $g(P) = P'$.

The isometry may reverse orientation: a convex polytope and its mirror image have congruent corresponding faces. Convexity of both polytopes is necessary, as flexible and non-unique nonconvex polyhedra show.

## Depends on

- [Faces of a convex polytope](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/faces.md): the faces of $P$ and $P'$ and their vertex sets.

## Proof depends on

- [Sign changes of dihedral angles at a vertex](vertex-sign-changes-lemma.md): with equal faces, every vertex has all dihedral labels $0$ or at least four sign changes.
- [Steinitz's theorem](../../../../Combinatorics/polytopes-simplicial-complexes/faces-of-convex-polytopes/steinitz.md): the graph of $P$ is planar and 3-connected.
- [Schlegel diagram of a convex 3-polytope](schlegel-diagram.md): the drawing preserves the facial cycles and the vertex orders up to a common reversal, so the sign-change counts are unchanged.
- [Sign counting lemma for plane graphs](sign-counting-lemma.md): all labels are $0$, so corresponding dihedral angles are equal.
- [Congruence from faces and dihedral angles](congruence-from-faces-and-dihedral-angles.md): one isometry realizes the prescribed vertex bijection.

## Sources

- I. Pak, *Lectures on Discrete and Polyhedral Geometry*, <https://www.math.ucla.edu/~pak/geompol8.pdf>, Theorem 26.1 (Cauchy theorem), with the traditional proof of §26.3 from Lemmas 26.4 and 26.5; "equal polytopes" there means that one can be moved into the other, and the proof concludes from equal faces and equal dihedral angles.
- I. Pak, [*Lectures on Discrete and Polyhedral Geometry*](https://www.math.ucla.edu/~pak/geompol8.pdf), lecture notes, 20 April 2010, §26.3, pp. 250–252: the cyclic orders before Lemma 26.4, the count by faces in the proof of Theorem 26.1 and the outer-face convention after Lemma 26.5. The projection through a face is in §11.4, pp. 104–105, Figure 11.4. The last step of the proof on pp. 251–252 uses reconstruction from faces and dihedral angles, also noted just after Theorem 26.8 (§26.5, p. 253).
- Wikipedia, *Cauchy's theorem (geometry)*, revision 1376647485 (25 September 2026).
