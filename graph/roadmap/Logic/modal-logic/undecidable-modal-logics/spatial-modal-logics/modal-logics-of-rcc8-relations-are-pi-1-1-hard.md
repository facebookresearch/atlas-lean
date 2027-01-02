# Modal logics of RCC8 relations over full region structures are Π¹₁-hard

For full concrete region structures of regular closed or convex regions, the modal logic of the RCC8 relations is $\Pi^1_1$-hard and hence not recursively enumerable, so it has no recursive axiomatization.

**Theorem (Lutz and Wolter).** Over the countably infinite set of propositional variables $p_1, p_2, \dots$ for $\mathcal{L}_{\mathrm{RCC8}}$, the [modal logics of topological relations](modal-logics-of-topological-relations.md) $L_{\mathrm{RCC8}}(\mathcal{TOP})$ (via [validity over $\mathcal{TOP}$](rcc8-validity-over-top.md)) and $L_{\mathrm{RCC8}}(\mathbb{R}^n, U_n)$ with $U_n \in \{\mathbb{R}^n_{\mathrm{reg}}, \mathbb{R}^n_{\mathrm{conv}}\}$ and $n \geq 1$ (via [validity over full Euclidean region families](rcc8-validity-over-euclidean-regions.md)) are $\Pi^1_1$-hard: every $\Pi^1_1$ set of natural numbers many-one reduces to the set of codes of formulas in each of them. In particular none of them is recursively enumerable (not [recognizable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)).

The page assumes that the formulas of $\mathcal{L}_{\mathrm{RCC8}}$, over the countably infinite set of propositional variables $p_1, p_2, \dots$, are coded by natural numbers through an effective coding computable in both directions: the code of a formula is computable from the formula, and from a natural number one can compute whether it codes a formula and, if it does, recover the formula.

By contrast, under the same coding over $p_1, p_2, \dots$, the logics of substructures of these concrete region structures are recursively enumerable for $\mathbb{R}^n_{\mathrm{reg}}$ and $\mathbb{R}^n_{\mathrm{rect}}$; for convex regions the source leaves the general case $n \geq 2$ open, and $n = 1$ is the rectangular case. In particular the complexity drops from $\Pi^1_1$-hard to r.e. for the full regular closed Euclidean families, although these logics stay undecidable.

## Depends on

- [Modal logics of topological relations](modal-logics-of-topological-relations.md)
- [Full regular closed region structures](full-topological-region-structures.md)
- [RCC8 modal validity over all topological spaces](rcc8-validity-over-top.md)
- [Euclidean convex regular closed regions](euclidean-convex-regions.md)
- [RCC8 modal validity over full Euclidean region families](rcc8-validity-over-euclidean-regions.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) — the classes $\Sigma^1_1$ and $\Pi^1_1$ of sets of natural numbers.
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md) — the many-one convention for hardness in the $\Sigma^1_1$ case.
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) — the computability condition on a many-one reduction.
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Recurrent tiling problem](../../quantified-modal-logics/recurrent-tiling-problem.md) — the requirement that the designated tile occur infinitely often in the first column.
- [The recurring tiling problem for the quadrant is Σ¹₁-complete](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurring-quadrant-tiling-is-sigma-1-1-complete.md) — $\Sigma^1_1$-hardness of this problem under many-one reductions.
- [The reduction formula of a domino system](undecidability-of-rcc8-modal-logics/domino-reduction-formula.md)
- [A satisfiable reduction formula gives a tiling of the quadrant](undecidability-of-rcc8-modal-logics/satisfiable-reduction-formula-gives-tiling.md)
- [A tiling of the quadrant makes the reduction formula satisfiable on a domino-ready structure](undecidability-of-rcc8-modal-logics/domino-ready-structures-satisfy-reduction-formula.md)
- [Region structures of ℝⁿ that contain all closed hyper-rectangles are domino ready](undecidability-of-rcc8-modal-logics/euclidean-rectangle-structures-are-domino-ready.md)

## Expansion

- The definition of $\Pi^1_1$-hardness under many-one reductions, without the injectivity requirement of the analytical hierarchy page.
- A computable extension of the domino reduction that assigns an RCC8 formula to each recurrent tiling instance. For each logic in the theorem, the formula must be satisfiable over the corresponding class of full region structures exactly when the instance admits a recurrent tiling.

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, 2006, doi:10.2168/LMCS-2(2:5)2006; read as arXiv:cs/0605064v2, <https://arxiv.org/abs/cs/0605064v2>: Theorem 15 in Section 6 of arXiv:cs/0605064v2 and its proof, with Theorems 13 and 14 (recursive enumerability) of the same section.
