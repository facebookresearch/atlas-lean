# The logic of a class containing a region structure of ℝⁿ with all closed hyper-rectangles is undecidable

Let $\mathcal{S} \subseteq \mathcal{RS}$ be a class of [general region structures](general-region-structures.md). Suppose that for some $n \geq 1$ and some set $U \subseteq \mathbb{R}^n_{\mathrm{reg}}$ of nonempty [regular closed](../topological-logics-with-connectedness-over-eucli/regular-closed-sets-and-frames.md) subsets of $\mathbb{R}^n$ that contains $\mathbb{R}^n_{\mathrm{rect}}$, the closed hyper-rectangles $\prod_{i=1}^{n} C_i$ with each $C_i$ a non-singleton closed interval of $\mathbb{R}$, the concrete region structure $\mathfrak{R}(\mathbb{R}^n, U)$ of the [modal logics of topological relations](../modal-logics-of-topological-relations.md) belongs to $\mathcal{S}$. Then $L_{\mathrm{RCC8}}(\mathcal{S})$ is undecidable: membership of a formula of $\mathcal{L}_{\mathrm{RCC8}}$ in $L_{\mathrm{RCC8}}(\mathcal{S})$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The page assumes that the formulas of $\mathcal{L}_{\mathrm{RCC8}}$, over the variables $p_1, p_2, \dots$, are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source states: "Theorem 5. Let $\mathcal{S} \subseteq \mathcal{RS}$ and suppose there exists $n > 0$ and a set $U \subseteq \mathbb{R}^n_{\mathsf{reg}}$ such that $\mathbb{R}^n_{\mathsf{rect}} \subseteq U$ and $\mathfrak{R}(\mathbb{R}^n, U) \in \mathcal{S}$. Then $L_{\mathsf{RCC8}}(\mathcal{S})$ is undecidable." (p. 12), and derives it from Theorem 11: "We now show that this theorem implies Theorem 5." (p. 20). It defines neither a coding of formulas nor undecidability; the page adds the coding and the reading of undecidability above.

## Depends on

- [General region structures](general-region-structures.md)
- [Modal logics of topological relations](../modal-logics-of-topological-relations.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Regular closed sets and frames](../topological-logics-with-connectedness-over-eucli/regular-closed-sets-and-frames.md)

## Proof depends on

- [The logic of a class of region structures with a domino-ready member is undecidable](domino-ready-classes-have-undecidable-logics.md)
- [Region structures of ℝⁿ that contain all closed hyper-rectangles are domino ready](euclidean-rectangle-structures-are-domino-ready.md)

## Sources

- C. Lutz and F. Wolter, "Modal logics of topological relations", *Logical Methods in Computer Science* 2(2), Paper 5, pp. 1–41, 2006, doi:10.2168/LMCS-2(2:5)2006; read as [arXiv:cs/0605064v2](https://arxiv.org/abs/cs/0605064v2), the journal's typeset article with its page numbers: Section 5, Theorem 5, p. 12, and its derivation from Theorem 11 and Lemma 12, p. 20.
