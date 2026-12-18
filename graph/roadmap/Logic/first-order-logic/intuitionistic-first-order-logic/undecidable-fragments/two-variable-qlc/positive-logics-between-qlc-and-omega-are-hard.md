# Positive fragments of superintuitionistic predicate logics between QLC and the logic of ⟨ℕ, ≤⟩ with constant domain ℕ are Σ⁰₁-hard with two variables, one binary letter and unary letters

Let $\mathcal{L}$ be the language of [superintuitionistic predicate logics](superintuitionistic-predicate-logics.md). Let $\mathfrak{G} \odot \mathbb{N}$ be the augmented frame over the Kripke frame $\mathfrak{G} = \langle \mathbb{N}, \leq \rangle$ in which every world has the domain $\mathbb{N}$, and let $\mathbf{QSIL}(\mathfrak{G} \odot \mathbb{N})$ be the set of formulas $\varphi \in \mathcal{L}$ valid on it: $n, \vec{a} \Vdash \varphi$ in every [Kripke model](../../kripke-models-for-iqc.md) $(\mathbb{N}, \leq, \{\mathcal{A}_n\}_{n \in \mathbb{N}})$ in which every $\mathcal{A}_n$ has the domain $\mathbb{N}$, for every $n \in \mathbb{N}$ and every vector $\vec{a}$ of natural numbers assigned to the free variables of $\varphi$. A formula is *positive* when it does not contain $\bot$, and the *positive fragment* $L^+$ of a superintuitionistic predicate logic $L$ is the set of positive formulas in $L$. Then for every superintuitionistic predicate logic $L$ with $\mathbf{QLC} \subseteq L \subseteq \mathbf{QSIL}(\mathfrak{G} \odot \mathbb{N})$, where $\mathbf{QLC}$ is [the logic of linear Kripke frames](predicate-logic-qlc.md), $L^+$ is $\Sigma^0_1$-hard in $\mathcal{L}_2$.

The page assumes that "a logic", in the source's statement, is a superintuitionistic predicate logic, and that the language with two individual variables, a single binary predicate letter and infinitely many unary predicate letters is the set $\mathcal{L}_2$ of formulas of $\mathcal{L}$ whose individual variables, free or bound, are among two distinct variables $x$ and $y$ and whose predicate letters are among one binary letter and countably many unary letters $P_0, P_1, \dots$, all fixed. It assumes that the formulas of $\mathcal{L}_2$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula of $\mathcal{L}_2$ and, if it does, the formula. A set $X$ of formulas is *$\Sigma^0_1$-hard in $\mathcal{L}_2$* when every recursively enumerable set of natural numbers many-one reduces to the set of codes of the formulas in $X \cap \mathcal{L}_2$, as in the second clause of [m-completeness for the recursively enumerable sets](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md).

## Remarks

The source's Theorem 8.3 (p. 15): for every logic $L$ with $\mathbf{QLC} \subseteq L \subseteq \mathtt{QSIL}(\mathfrak{G} \odot \mathbb{N})$, the set $L^+$ is $\Sigma^0_1$-hard in the source's two-variable language, with one binary letter and an infinite supply of unary letters (the page's $\mathcal{L}_2$). A formula $\varphi$ counts as positive there when $\bot$ does not occur in $\varphi$, and the positive fragment $L^+$ of a superintuitionistic logic $L$ is the set of the positive formulas that belong to $L$ (p. 14); $\mathfrak{G}$ is the frame $\langle \mathbb{N}, \leqslant \rangle$ (p. 7). The source defines neither "a logic" in this statement nor $\Sigma^0_1$-hardness, and fixes neither the letters of the language nor a coding of its formulas; the page adds the reading of "a logic", the language $\mathcal{L}_2$, the coding and the reading of hardness above.

## Depends on

- [Superintuitionistic predicate logics](superintuitionistic-predicate-logics.md)
- [The superintuitionistic predicate logic QLC of linear Kripke frames](predicate-logic-qlc.md)
- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)
- [Kripke models for intuitionistic first-order logic](../../kripke-models-for-iqc.md)
- [m-complete for the recursively enumerable sets](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [The superintuitionistic predicate logic QLC of linear Kripke frames](predicate-logic-qlc.md)
- [The quadrant tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, [doi:10.1016/j.apal.2026.103811](https://doi.org/10.1016/j.apal.2026.103811); read as [arXiv:2505.00531v2](https://arxiv.org/abs/2505.00531v2), the latest arXiv version, titled there "Superintuitionistic predicate logics of linear frames: undecidability with two individual variables", since the published version could not be opened; page and theorem numbers are those of arXiv:2505.00531v2: Section 2, pp. 2–3 (augmented frames, $\mathfrak{F} \odot \mathcal{D}$ and $\mathtt{QSIL}\,\mathscr{C}$), Section 3, p. 4 (the tiling problem), Section 5, pp. 7–12 (Lemmas 5.1 and 5.2), and Section 8, pp. 14–15 (positive formulas, Lemmas 8.1 and 8.2 and Theorem 8.3).
