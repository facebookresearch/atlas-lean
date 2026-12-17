# A finitely presented subgroup of the square of a hyperbolic group can have unsolvable membership and conjugacy problems

There is a torsion-free word-hyperbolic group $\Gamma$ and a finitely presented subgroup $P \subseteq \Gamma \times \Gamma$ such that membership in $P$ is undecidable and $P$ has unsolvable conjugacy problem, although $\Gamma \times \Gamma$ is biautomatic with solvable conjugacy problem.

**Theorem (Baumslag–Bridson–Miller–Short).** There exist a torsion-free word-hyperbolic group $\Gamma$ and a finitely presented subgroup $P \subseteq \Gamma \times \Gamma$ such that there is no algorithm deciding membership in $P$, and the conjugacy problem for $P$ is unsolvable. One can arrange for $\Gamma$ to be the fundamental group of a compact negatively curved $2$-complex.

Conventions: membership refers to the fixed subgroup $P$ of the fixed group $\Gamma \times \Gamma$: given a word in the generators of $\Gamma \times \Gamma$, decide whether it lies in $P$. The ambient group $\Gamma \times \Gamma$, a direct product of hyperbolic groups, is biautomatic and has solvable conjugacy problem, so finitely presented subgroups of biautomatic groups need not inherit these properties. The source also shows that there is such a $P$ for which membership in its normalizer is undecidable.

## Depends on

- [Word-hyperbolic groups](../../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md)
- [Membership problem for a subset of a finitely generated group](../submonoid-and-rational-subset-membership/membership-problem-for-a-subset.md)
- [Solvable conjugacy problem for a quotient of a free group](../../decision-problems-in-free-abelianized-extensions/conjugacy-problem-solvable.md)
- [Group](../../../group-basics/group.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Subgroup](../../../group-basics/subgroup.md)
- [Direct product of two groups](../../../group-basics/products-and-standard-examples/direct-product-of-groups.md)
- [Normalizer of a subset of a group](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md)

## Proof depends on

- [The 1-2-3 Theorem](one-two-three-theorem.md)
- [A centralizer criterion for an unsolvable conjugacy problem](centralizer-criterion-unsolvable-conjugacy.md)
- [Centralizers of infinite-order elements in word-hyperbolic groups are virtually cyclic](../../../../Geometry/geometric-group-theory/hyperbolic-groups/centralizers-in-hyperbolic-groups.md)
- [Eilenberg–MacLane space](../../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md)
- [Solvable word problem](../../word-problem-for-groups/word-problem-solvable.md)
- [CAT(0) spaces](../../../../Geometry/metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md)
- [Closed geodesic](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md)

## Expansion

Start from a finitely presented group $Q$ with a finite $2$-dimensional classifying space and unsolvable word problem, which exists by a theorem of Collins and Miller. An enhanced Rips construction gives a short exact sequence $1 \to N \to \Gamma \to Q \to 1$ with $\Gamma$ torsion-free hyperbolic and $N$ finitely generated. The fiber product $P = \{(\gamma, \gamma') : \gamma N = \gamma' N\} \subseteq \Gamma \times \Gamma$ is finitely presented by the 1-2-3 Theorem of the same paper. As in Mikhailova's construction for $F_2 \times F_2$ (see the [page on membership in F₂ × F₂](membership-problem-in-f2-times-f2-unsolvable.md)), a word $w$ in the generators of the first factor defines an element of $P$ exactly when it represents $1$ in $Q$, so membership in $P$ is undecidable, and an analysis of centralizers in $P$, using that centralizers of nontrivial elements of $\Gamma$ are cyclic, shows that its conjugacy problem is unsolvable.

- Define a group to be torsion-free if its only element of finite order is the identity (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem A, p. 458).
- Define the fundamental group $\pi_1(X,x_0)$ of a path-connected space $X$ as the group of homotopy classes of loops at $x_0$ under concatenation (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem A, p. 458).
- Define a geodesic metric space to be non-positively curved if every point has a neighbourhood that is [CAT(0)](../../../../Geometry/metric-geometry/nonpositive-curvature/cat-0-spaces/is-catzero.md) in the induced metric (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem 3.1 and the paragraph after it, p. 466, citing M. R. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999).
- Define a geodesic metric space to be negatively curved if it is locally CAT($\kappa$) for some $\kappa<0$, and call a $2$-complex compact negatively curved if it is a compact $2$-complex with such a metric (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem 3.1 and the paragraph after it, p. 466, citing M. R. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999).
- Define a piecewise hyperbolic $2$-complex as a $2$-complex whose $2$-cells are convex polygons in the hyperbolic plane glued along their sides by isometries, with the induced length metric (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem 3.1 and the paragraph after it, p. 466, citing M. R. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999).
- Define a right-angled hyperbolic pentagon as a geodesic pentagon in the hyperbolic plane all of whose interior angles equal $\pi/2$ (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem 3.1 and the paragraph after it, p. 466, citing M. R. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999).
- Define a group $G$ to be biautomatic if it has a finite generating set $A$ and a regular language $L\subseteq(A\cup A^{-1})^*$ mapping onto $G$ whose words satisfy the two-sided fellow-traveller property (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem B, p. 458, and Introduction, items (2) and (4), p. 459).
- Prove that there is a finitely presented group $Q$ with a finite $2$-dimensional [Eilenberg–MacLane space](../../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md) $K(Q,1)$ and unsolvable [word problem](../../word-problem-for-groups/word-problem-solvable.md) (used without proof in Baumslag, Bridson, Miller and Short, 2000, proof of Theorem A′, p. 467, citing D. J. Collins and C. F. Miller III, *The word problem in groups of cohomological dimension 2*, LMS Lecture Notes 270, 1998).
- Prove that there is an algorithm associating to every finite presentation of a group $Q$ a compact, negatively curved, piecewise hyperbolic $2$-complex $K$ with a single vertex $x_0$, whose $2$-cells are right-angled hyperbolic pentagons, and a short exact sequence $1 \to N \to \pi_1(K,x_0) \to Q \to 1$ in which $N$ has a finite generating set $a$ of cardinality at least $2$, each $1$-cell of $K$ is the unique [closed geodesic](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md) in its homotopy class, and each element of $a$ is represented by a $1$-cell of $K$ (used without proof in Baumslag, Bridson, Miller and Short, 2000, Theorem 3.1(1)–(7), p. 466, citing D. Wise, *Incoherent negatively curved groups*, Proc. Amer. Math. Soc. 126 (1998), and M. R. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999).
- Prove that the fundamental group of a compact non-positively curved space is torsion-free (used without proof in Baumslag, Bridson, Miller and Short, 2000, paragraph after Theorem 3.1, p. 466, citing M. R. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999).
- Prove that the fundamental group of a compact strictly negatively curved $2$-complex is [word-hyperbolic](../../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md) (used without proof in Baumslag, Bridson, Miller and Short, 2000, paragraph after Theorem 3.1, p. 466, and Introduction, item (1), p. 459, citing M. R. Bridson and A. Haefliger, *Metric spaces of non-positive curvature*, Springer, 1999, and M. Gromov, *Hyperbolic groups*, in *Essays on group theory*, MSRI Publ. 8, Springer, 1987).
- Prove that a torsion-free group containing an infinite cyclic subgroup of finite index is infinite cyclic (used without proof in Baumslag, Bridson, Miller and Short, 2000, paragraph after Theorem 3.1, p. 466).
- Prove that a word $w$ in the generators $(x_i,1)$ of $\Gamma\times\Gamma$ defines an element of $P$ if and only if the same word in the generators $x_i$ represents $1$ in $Q$ (Baumslag, Bridson, Miller and Short, 2000, proof of Theorem A′, p. 467).

## Sources

- Gilbert Baumslag, Martin R. Bridson, Charles F. Miller III and Hamish Short, *Fibre products, non-positive curvature, and decision problems*, Comment. Math. Helv. 75 (2000), no. 3, 457–477, https://doi.org/10.1007/s000140050136, read in the open-access publisher copy at https://ems.press/content/serial-article-files/42872: the statement is Theorem A of its introduction, with the remark on the solvable conjugacy problem of $\Gamma \times \Gamma$ after Theorem B, and the normalizer result is Corollary 5.2.
