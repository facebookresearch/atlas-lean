# The domino problem is undecidable on surface groups

For every $g \ge 1$, the fundamental group of the closed orientable surface of genus $g$ has undecidable domino problem.

For $g \ge 1$ let

$$
G_g = \langle a_1, b_1, \dots, a_g, b_g \mid [a_1, b_1] \cdots [a_g, b_g] \rangle, \qquad [a, b] = aba^{-1}b^{-1},
$$

the fundamental group of the closed orientable surface of genus $g$. The domino problem of $G_2$ is undecidable (Theorem 17 of the source), and hence the domino problem of $G_g$ is undecidable for every $g \ge 1$ (Corollary 18).

## Depends on

- [Domino problem of a finitely generated group](domino-problem-of-a-group.md)
- [Group](../../../GroupTheory/group-basics/group.md)
- [Surface groups](../../../GroupTheory/presentations-and-decision-problems/free-subgroups-of-one-relator-groups/is-surface-group.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [The domino problem is undecidable on orbit graphs of expanding substitutions](domino-problem-undecidable-orbit-graphs.md)
- [The domino problem is undecidable on the surface group of genus two](domino-problem-undecidable-genus-two.md)

## Expansion

For $g = 1$, $G_1 \cong \mathbb{Z}^2$ and the domino problem is, with the answers yes and no exchanged, the Wang tiling problem, undecidable by Berger. For $g \ge 2$ all the groups $G_g$ are commensurable, and decidability of the domino problem is a commensurability invariant, so the case $g = 2$ suffices. The source proves that the domino problem is undecidable on every orbit graph of a non-deterministic substitution with an expanding eigenvalue (Theorem 7), extending Kari's theorem for the hyperbolic plane, and then simulates such an orbit graph on the Cayley graph of $G_2$: finitely many local rules give directions to the edges at each vertex, every solution of the rules identifies the vertices of $G_2$ with those of the orbit graph, and the edges of the orbit graph become bounded paths that can be read off from the directions. This gives a reduction to the domino problem of $G_2$. The source also notes that if every one-ended hyperbolic group contains a surface group (Gromov's question), then a hyperbolic group has decidable domino problem exactly when it is virtually free.

- Prove that $G_1 \cong \mathbb{Z}^2$ (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 5.1).
- Prove that the domino problem of $G_1$ and the [tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md) are decidable or undecidable together, with opposite answers. For a finite set of Wang tiles, take the tiles as the alphabet on the square lattice $G_1\cong\mathbb Z^2$ and forbid the pairs of horizontal or vertical neighbors whose colors on the common edge differ. The tiles cover the plane exactly when this instance is not in $\mathrm{DP}(G_1)$, the set of the instances with empty subshift, so the negated answer decides tileability. Conversely, an instance on $\mathbb Z^2$ becomes a tile set whose tiles are the allowed square blocks of a suitable size, with the overlaps of neighboring blocks as edge colors (stated without proof in Aubrun, Barbieri and Moutot, 2019, Section 1).
- Prove that the surface groups $G_g$ for $g \ge 2$ are pairwise commensurable (used without proof in Aubrun, Barbieri and Moutot, 2019, Section 5.1, citing Climenhaga and Katok, From Groups to Geometry and Back, 2017, Proposition 6.7).
- Prove that commensurable finitely generated groups have domino problems with the same decidability status (used without proof in Aubrun, Barbieri and Moutot, 2019, Section 5.1, citing Berthé and Rigo (eds.), *Sequences, Groups, and Number Theory*, 2018, Corollary 9.53).

## Sources

- N. Aubrun, S. Barbieri and E. Moutot, "The domino problem is undecidable on surface groups", 44th International Symposium on Mathematical Foundations of Computer Science (MFCS 2019), Leibniz International Proceedings in Informatics (LIPIcs) 138 (2019), article 46, https://doi.org/10.4230/LIPIcs.MFCS.2019.46; arXiv:1811.08420v1 (Theorem 7, Theorem 17 and Corollary 18 of arXiv:1811.08420v1).
