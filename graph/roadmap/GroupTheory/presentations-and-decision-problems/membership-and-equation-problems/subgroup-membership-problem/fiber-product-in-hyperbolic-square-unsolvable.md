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
- [Closed geodesic](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md)

## Proof depends on

- [The 1-2-3 Theorem](one-two-three-theorem.md)
- [A centralizer criterion for an unsolvable conjugacy problem](centralizer-criterion-unsolvable-conjugacy.md)
- [Centralizers of infinite-order elements in word-hyperbolic groups are virtually cyclic](../../../../Geometry/geometric-group-theory/hyperbolic-groups/centralizers-in-hyperbolic-groups.md)

## Expansion

- Define torsion-free groups (used without definition in Baumslag–Bridson–Miller–Short, Theorem A, p. 458).
- Define the fundamental group of a path-connected space (used without definition in Baumslag–Bridson–Miller–Short, Theorem A, p. 458).
- Define compact negatively curved $2$-complexes (used without definition in Baumslag–Bridson–Miller–Short, Theorem A, p. 458).
- Define non-positively curved spaces (used without definition in Baumslag–Bridson–Miller–Short, Theorem 3.1 and the paragraph after it, p. 466).
- Define piecewise hyperbolic $2$-complexes (used without definition in Baumslag–Bridson–Miller–Short, Theorem 3.1 and the paragraph after it, p. 466).
- Define right-angled hyperbolic pentagons (used without definition in Baumslag–Bridson–Miller–Short, Theorem 3.1 and the paragraph after it, p. 466).
- Define biautomatic groups (used without definition in Baumslag–Bridson–Miller–Short, remark after Theorem B, p. 458).
- Prove that there is a finitely presented group $Q$ with a finite $2$-dimensional [Eilenberg–MacLane space](../../../../Topology/algebraic-topology/homotopy-theory/is-eilenberg-maclane-space.md) $K(Q,1)$ and unsolvable [word problem](../../word-problem-for-groups/word-problem-solvable.md) (used without proof in Baumslag–Bridson–Miller–Short, proof of Theorem A′, p. 467, citing Collins and Miller).
- Prove that there is an algorithm associating to every finite presentation of a group $Q$ a compact, negatively curved, piecewise hyperbolic $2$-complex $K$ with a single vertex $x_0$, whose $2$-cells are right-angled hyperbolic pentagons, and a short exact sequence $1 \to N \to \pi_1(K,x_0) \to Q \to 1$ in which $N$ has a finite generating set $a$ of cardinality at least $2$, each $1$-cell of $K$ is the unique [closed geodesic](../../../../Geometry/metric-geometry/geodesics-in-metric-spaces/is-closed-geodesic.md) in its homotopy class, and each element of $a$ is represented by a $1$-cell of $K$ (Theorem 3.1(1)–(7), p. 466, cited from Wise and from Bridson–Haefliger).
- Prove that the fundamental group of a compact non-positively curved space is torsion-free (used without proof in Baumslag–Bridson–Miller–Short, after Theorem 3.1, p. 466, citing Bridson–Haefliger).
- Prove that the fundamental group of a compact strictly negatively curved $2$-complex is [word-hyperbolic](../../../../Geometry/geometric-group-theory/hyperbolic-groups/is-hyperbolic.md) (used without proof after Theorem 3.1, p. 466).
- Prove that a torsion-free group containing an infinite cyclic subgroup of finite index is infinite cyclic (used without proof in Baumslag–Bridson–Miller–Short, after Theorem 3.1, p. 466).

## Sources

- Gilbert Baumslag, Martin R. Bridson, Charles F. Miller III and Hamish Short, *Fibre products, non-positive curvature, and decision problems*, Comment. Math. Helv. 75 (2000), no. 3, 457–477, https://doi.org/10.1007/s000140050136, read in the open-access publisher copy at https://ems.press/content/serial-article-files/42872: the statement is Theorem A of its introduction, with the remark on the solvable conjugacy problem of $\Gamma \times \Gamma$ after Theorem B, and the normalizer result is Corollary 5.2.
