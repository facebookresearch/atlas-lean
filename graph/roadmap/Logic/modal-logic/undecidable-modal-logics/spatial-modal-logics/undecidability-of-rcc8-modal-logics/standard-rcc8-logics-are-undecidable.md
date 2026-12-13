# RCC8 logics over all region structures, TOP and Euclidean regions, and their substructure logics, are undecidable

Let $\mathcal{S}$ be one of the following classes of region structures: the class $\mathcal{RS}$ of all [general region structures](general-region-structures.md); the class $\mathcal{TOP}$ of the concrete region structures $\mathfrak{R}(\mathfrak{T}, \mathfrak{T}_{\mathrm{reg}})$ for nonempty [topological spaces](../../../../../Topology/topological-spaces/topological-space.md) $\mathfrak{T}$, with $\mathfrak{T}_{\mathrm{reg}}$ the set of all nonempty [regular closed](../topological-logics-with-connectedness-over-eucli/regular-closed-sets-and-frames.md) subsets of $\mathfrak{T}$; or, for some $n \geq 1$, the one-element class $\{\mathfrak{R}(\mathbb{R}^n, \mathbb{R}^n_{\mathrm{reg}})\}$, $\{\mathfrak{R}(\mathbb{R}^n, \mathbb{R}^n_{\mathrm{conv}})\}$ or $\{\mathfrak{R}(\mathbb{R}^n, \mathbb{R}^n_{\mathrm{rect}})\}$ of the region structure of the nonempty regular closed, the nonempty [convex](../../../../../Geometry/convex-geometry/convex-set.md) regular closed, or the closed hyper-rectangular subsets of $\mathbb{R}^n$, all as on the page on [modal logics of topological relations](../modal-logics-of-topological-relations.md). Then the logic $L_{\mathrm{RCC8}}(\mathcal{S})$ and the [substructure logic](substructure-logics.md) $L^{\mathsf{S}}_{\mathrm{RCC8}}(\mathcal{S})$ are both undecidable: for each of them, membership of a formula of $\mathcal{L}_{\mathrm{RCC8}}$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the formulas of $\mathcal{L}_{\mathrm{RCC8}}$, over the variables $p_1, p_2, \dots$, are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "Concerning the logics introduced in Section 4, we thus obtain the following: Corollary 6. The logics $L_{\mathsf{RCC8}}(\mathcal{S})$ and $L^{\mathsf{S}}_{\mathsf{RCC8}}(\mathcal{S})$ are undecidable, for $\mathcal{S}$ one of $\mathcal{RS}$, $\mathcal{TOP}$, $\mathfrak{R}(\mathbb{R}^n, \mathbb{R}^n_{\mathsf{reg}})$, $\mathfrak{R}(\mathbb{R}^n, \mathbb{R}^n_{\mathsf{conv}})$, and $\mathfrak{R}(\mathbb{R}^n, \mathbb{R}^n_{\mathsf{rect}})$, with $n > 0$." (p. 13), with "$\mathcal{TOP}$ denotes the class of all region structures $\mathfrak{R}(\mathfrak{T}, \mathfrak{T}_{\mathsf{reg}})$." (p. 6) and "If $\mathcal{S} = \{\mathfrak{R}(\mathfrak{T}, U_{\mathfrak{T}})\}$ for some topological space $\mathfrak{T}$ with regions $U_{\mathfrak{T}}$, then we abbreviate $L_{\mathsf{RCC8}}(\mathcal{S})$ by writing $L_{\mathsf{RCC8}}(\mathfrak{T}, U_{\mathfrak{T}})$." (p. 9). As the source admits as regions "any non-empty set of non-empty regular closed sets" (p. 6), the page writes out that the spaces in $\mathcal{TOP}$ are nonempty. The source defines neither a coding of formulas nor undecidability; the page adds the coding and the reading of undecidability above.

## Depends on

- [General region structures](general-region-structures.md)
- [Logics of substructures of region structures](substructure-logics.md)
- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Regular closed sets and frames](../topological-logics-with-connectedness-over-eucli/regular-closed-sets-and-frames.md)
- [Convex set](../../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on

- [The logic of a class containing a region structure of ℝⁿ with all closed hyper-rectangles is undecidable](classes-with-all-rectangles-have-undecidable-logics.md)
- [Every concrete region structure is a general region structure](concrete-region-structures-are-general.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 2, p. 6 (the class $\mathcal{TOP}$), Section 4, p. 9 (the logic of a single region structure), and Section 5, Corollary 6, p. 13.
