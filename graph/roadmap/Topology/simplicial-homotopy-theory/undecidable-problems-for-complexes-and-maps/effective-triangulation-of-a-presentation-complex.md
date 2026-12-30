# Effective triangulation of a presentation complex

Let $P=\langle x_1,\ldots,x_n\mid r_1,\ldots,r_m\rangle$ be a finite presentation, where $n,m\ge 0$ and each $r_j$ is a word in the generators and their inverses. Write $G(P)$ for the free group on the generators modulo the normal closure of the relators.

The **presentation complex** $X_P$ is the CW complex with one vertex $v$, one oriented loop edge at $v$ for each generator and one $2$-cell for each entry of the relator list. Parametrize the attaching loop on $[0,1]$ with its endpoints identified. For a word of length $k>0$, read its letters in order on $k$ equal successive subintervals, traversing the corresponding edge once at constant speed, forwards for $x_i$ and backwards for $x_i^{-1}$. The empty word gives the constant loop at $v$.

**Theorem.** There is an algorithm that takes $P$ and outputs the vertices and faces of a finite connected abstract simplicial complex $K$ of dimension at most $2$ and a vertex $u$ of $K$. There is a homeomorphism from the geometric realization $|K|$ onto $X_P$ taking $u$ to $v$, and

$$
\pi_1(|K|,u)\cong\pi_1(X_P,v)\cong G(P).
$$

## Depends on

- [Finitely presented group](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/finitely-presented-group.md)
- [Group given by generators and relations](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [CW complexes](../../algebraic-topology/homotopy-theory/cw-complex.md)
- [Fundamental group at a base point](../../algebraic-topology/fundamental-group/fundamental-group.md)
- [Finite abstract simplicial complex](../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)
- [Homeomorphism](../../topological-spaces/homeomorphism.md)
- [Computability by multi-stack Turing machines](../../../TheoryOfComputation/equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/computable-iff-nonempty-tm2-computable.md)

## Proof depends on

- [Seifert–van Kampen for an open two-set cover (fundamental groupoids)](../../not-yet-classified/van-kampen/seifert-van-kampen-fundamental-groupoid.md)
- [Fundamental group of the circle](../../algebraic-topology/homotopy-theory/homotopy-groups-of-spheres/pi1-circle-mul-equiv-int.md)
- [A free group is the free product of its infinite cyclic factors](../../../GroupTheory/presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/free-products-and-amalgams/free-group-as-free-product-of-cyclic-groups.md)
- [Homeomorphisms induce isomorphisms of based fundamental groups](../../not-yet-classified/fundamental-group-iso/mul-equiv-of-homeomorph-at.md)

## Expansion

Link the free basis of the fundamental group of a bouquet of circles and the kernel of the map induced by attaching $2$-cells. For the triangulation, link the finite $\Delta$-complex description of the word attachments and the conversion of its face incidences into a simplicial complex by barycentric subdivision. Account for repeated traversals of an edge and for empty relators.

## Sources

- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, online edition dated 26 October 2022. Chapter 0, pp. 5–6 (cell attachments and Example 0.3); §1.2, Example 1.21, p. 43, Proposition 1.26(a), pp. 49–50, and the proof of Corollary 1.28, p. 52 (the presentation complex and its fundamental group).
- Hatcher, same edition, §2.1, pp. 102–104 and 107 (face identifications and simplicial complexes), pp. 119–120 (barycentric subdivision) and Exercise 23, p. 133 (the subdivision criterion). The effective triangulation from a list of relator words is derived here; these passages supply the subdivision construction, not an algorithm on presentations.
