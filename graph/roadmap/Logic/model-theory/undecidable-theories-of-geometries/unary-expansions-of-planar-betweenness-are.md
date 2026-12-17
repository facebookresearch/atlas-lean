# Unary expansions of planar betweenness structures have Σ⁰₁-hard theories

If a set T of points of a Euclidean space contains a piece of a two-dimensional flat in a suitably dense way, then the first-order theory of all expansions of (T, β) by one unary predicate is Σ⁰₁-hard, hence undecidable.

**Theorem (Kuusisto, Meyers and Virtema).** Let $T \subseteq \mathbb R^n$ and let $\beta$ be the corresponding betweenness relation. If $T$ [extends linearly in 2D](affine-betweenness-structures.md), then the first-order theory of the unary expansion class $\mathcal E(T, \beta)$ is $\Sigma^0_1$-hard.

This applies for instance to $(\mathbb R^2, \beta)$, $(\mathbb Q^2, \beta)$, the plane of algebraic reals and $([0, 1]^3, \beta)$. Extending linearly in 1D does not suffice: the monadic $\Pi^1_1$-theory of $(\mathbb R, \beta)$ is decidable.

## Depends on

- [Affine betweenness structures](affine-betweenness-structures.md)
- [The arithmetical class $\Sigma_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Labelled supergrids are uniformly interpretable in Cartesian frames of sets extending linearly in 2D](labelled-supergrids-are-interpretable-in-cartesian-frames-of-planar-sets.md)
- [The arithmetical class $\Pi_n$](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Expansion

The proof reduces the complement of the tiling problem for the quadrant grid, which is $\Sigma^0_1$-complete because the tiling problem is $\Pi^0_1$-complete (Berger). Using the unary predicate together with constants $p_0, p_x, p_y$, first-order sentences define labeled *Cartesian frames* inside $(T, \beta)$, configurations built from discretely spaced sequences of points along lines, in which grid points are intersections of lines (Lemma 4.12). Since $T$ extends linearly in 2D, there is a uniform interpretation of a class of labeled *supergrids*, structures containing the grid, in these frames (Lemma 4.13). For a tile set $S$ the sentence $\psi_S = \varphi^S_{Cf} \wedge I(\varphi_S)$ has a model expanding $(T, \beta)$ iff the grid is $S$-tilable, so $S$ admits no tiling iff $\neg\psi_S$ belongs to the theory. The linked tiling page states only that the tiling problem is undecidable; $\Sigma^0_1$-hardness needs that it is $\Pi^0_1$-complete (Theorem 2.2 of the source, after Berger), and a complete expansion links a page for that and for the interpretation lemmas 4.12 and 4.13.

- Define, for a nonempty finite set $S$ of tile symbols, the unary relation symbols $P_t$ of tile types $t : \{0, 1, 2, 3\} \to \mathbb N$ whose values are the top, right, bottom and left colours, $S$-tilable $\{H, V\}$-structures, those with an expansion to $\{H, V\} \cup S$ in which every point carries exactly one tile symbol and adjacent tiles match their colours (Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Section 2.4).
- Prove that the tiling problem for the quadrant grid is [$\Pi^0_1$-complete](../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md) (used without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Theorem 2.2, citing R. Berger, *The undecidability of the domino problem*, 1966).
- Prove that the grid $(\mathbb N^2, H, V)$, with $H$ and $V$ its horizontal and vertical successor relations, is $S$-tilable if and only if some $\{H, V\}$-structure that has the grid as a substructure is $S$-tilable (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Section 2.4).
- Prove that there is a first-order sentence $\varphi_S$ over $\{H, V\} \cup S$, computable from $S$, such that an $\{H, V\}$-structure $A$ is $S$-tilable if and only if some expansion of $A$ to $\{H, V\} \cup S$ satisfies $\varphi_S$ (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Lemma 2.5).
- Prove that the $S$-labelled Cartesian frames with domain $T$ are defined among the expansions $(T, \beta, P, p_0, p_x, p_y)$ by a first-order sentence $\varphi^S_{\mathrm{Cf}}$ computable from $S$ (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Lemma 4.12).
- Prove that a uniform interpretation $I$ of a class $\mathcal A$ in a class $\mathcal C$ satisfies, for every first-order sentence $\varphi$ of the vocabulary of $\mathcal A$: some structure of $\mathcal A$ satisfies $\varphi$ if and only if some structure of $\mathcal C$ satisfies $I(\varphi)$ (stated without proof in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, Lemma 2.1).
- Prove that the grid is $S$-tilable if and only if some expansion of $(T, \beta)$ to $\{\beta, P, p_0, p_x, p_y\}$ satisfies $\psi_S = \varphi^S_{\mathrm{Cf}} \wedge I(\varphi_S)$ (Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, proof of Theorem 4.15).
- Prove that the complement of a $\Pi^0_1$-hard problem is $\Sigma^0_1$-hard (Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, footnote to the proof of Theorem 4.15).
- Prove that replacing $p_0$, $p_x$ and $p_y$ by existentially quantified variables and negating the result reduces the complement of the tiling problem to the first-order theory of the unary expansion class of $(T, \beta)$ (not covered in Kuusisto, Meyers and Virtema, 2013, arXiv:1310.8200v3, proof of Theorem 4.15).

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, "Undecidable First-Order Theories of Affine Geometries", *Logical Methods in Computer Science* 9(4), 2013, paper 26, pp. 1–23, <https://doi.org/10.2168/LMCS-9(4:26)2013>; numbers from arXiv:1310.8200v3, <https://arxiv.org/abs/1310.8200v3>: Section 2.4 (tiling problems, Theorem 2.2), Section 4: Lemmas 4.12 and 4.13, Theorem 4.15 and the remark following it.
- arXiv:1310.8200v3 (2013), read; published as A. Kuusisto, J. Meyers and J. Virtema, *Undecidable first-order theories of affine geometries*, Logical Methods in Computer Science 9(4) (2013), paper 26. The step locators follow the arXiv version.
