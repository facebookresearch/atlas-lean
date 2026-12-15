# The positive fragments of QLC and QLC.cd are Σ⁰₁-complete with two variables, one binary letter and unary letters

Let $\mathcal{L}$ be the language of [superintuitionistic predicate logics](superintuitionistic-predicate-logics.md). A formula is *positive* when it does not contain $\bot$. Then the positive fragments $\mathbf{QLC}^+$ and $\mathbf{QLC.cd}^+$, the sets of positive formulas in [$\mathbf{QLC}$](predicate-logic-qlc.md), the logic of linear Kripke frames, and in [$\mathbf{QLC.cd}$](predicate-logic-qlc-cd.md), are $\Sigma^0_1$-complete in $\mathcal{L}_2$.

The page assumes that the language with two individual variables, a single binary predicate letter and infinitely many unary predicate letters is the set $\mathcal{L}_2$ of formulas of $\mathcal{L}$ whose individual variables, free or bound, are among two distinct variables $x$ and $y$ and whose predicate letters are among one binary letter and countably many unary letters $P_0, P_1, \dots$, all fixed. It assumes that the formulas of $\mathcal{L}_2$ are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula of $\mathcal{L}_2$ and, if it does, the formula. A set $X$ of formulas is *$\Sigma^0_1$-complete in $\mathcal{L}_2$* when the set of codes of the formulas in $X \cap \mathcal{L}_2$ is [m-complete for the recursively enumerable sets](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md): it is recursively enumerable, and every recursively enumerable set of natural numbers many-one reduces to it.

## Remarks

The source states: "**Corollary 8.4.** *The positive fragments of both $\mathbf{QLC}$ and $\mathbf{QLC.cd}$ are $\Sigma^0_1$-complete, even in the language with two individual variables, a single binary predicate letter, and infinitely many unary predicate letters.*" (p. 15), introduced by "As a corollary of Theorem 8.3 we immediately obtain the following statement." (p. 15), with "A formula $\varphi$ is *positive* if $\varphi$ does not contain occurrences of $\bot$. For a superintuitionistic logic $L$, let $L^+$ denote the *positive fragment* of $L$, i.e., the subset of $L$ consisting of the positive formulas." (p. 14). The source does not define $\Sigma^0_1$-completeness and fixes neither the letters of the language nor a coding of its formulas; the page adds the language $\mathcal{L}_2$, the coding and the reading of completeness above.

## Depends on

- [Superintuitionistic predicate logics](superintuitionistic-predicate-logics.md)
- [The superintuitionistic predicate logic QLC of linear Kripke frames](predicate-logic-qlc.md)
- [The superintuitionistic predicate logic QLC.cd](predicate-logic-qlc-cd.md)
- [Quantified intuitionistic logic $\mathbf{QInt}$](../quantified-intuitionistic-logic-qint.md)
- [m-complete for the recursively enumerable sets](../../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-complete.md)

## Proof depends on

- [Positive fragments of superintuitionistic predicate logics between QLC and the logic of ⟨ℕ, ≤⟩ with constant domain ℕ are Σ⁰₁-hard with two variables, one binary letter and unary letters](positive-logics-between-qlc-and-omega-are-hard.md)
- [The superintuitionistic predicate logic QLC of linear Kripke frames](predicate-logic-qlc.md)
- [The superintuitionistic predicate logic QLC.cd](predicate-logic-qlc-cd.md)

## Sources

- M. Rybakov, "Superintuitionistic predicate logics of linear Kripke frames: undecidability with two individual variables", *Annals of Pure and Applied Logic* 177(10), 2026, article 103811, [doi:10.1016/j.apal.2026.103811](https://doi.org/10.1016/j.apal.2026.103811); read as [arXiv:2505.00531v2](https://arxiv.org/abs/2505.00531v2), the latest arXiv version, titled there "Superintuitionistic predicate logics of linear frames: undecidability with two individual variables", since the published version could not be opened; page and theorem numbers are those of arXiv:2505.00531v2: Section 8, pp. 14–15 (positive formulas, Theorem 8.3 and Corollary 8.4).
