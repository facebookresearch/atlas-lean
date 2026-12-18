# Two-variable quantified modal logics with constant domains are undecidable if a frame for $L$ has a point with infinitely many successors

Let $L$ be a propositional modal logic, whose members are [modal formulas](../kripke-semantics/formula.md), and call a [Kripke frame](../kripke-semantics/kripke-model.md) $(W, R)$ a *frame for $L$* when every formula of $L$ is valid on it, that is, [globally valid](../kripke-semantics/valid.md) in every model on $(W, R)$. Suppose that some frame $(W, R)$ for $L$ contains a point with infinitely many successors: there are a point $w \in W$ and an infinite set $V \subseteq W$ such that $wRv$ for every $v \in V$. Let $\mathbf{Q}^cL$ be the set of formulas of the [quantified modal language](quantified-modal-logic-ql.md) that belong to the [constant-domain logic $\mathbf{L}_c(W', R')$](first-order-modal-logics-of-linear-frames.md) of every frame $(W', R')$ for $L$: the formulas true at every world, under every assignment into the domain, of every model on every predicate frame over $(W', R')$ whose worlds all have one and the same nonempty domain. Then the two-variable fragment of $\mathbf{Q}^cL$ is undecidable: the set of formulas of $\mathbf{Q}^cL$ whose individual variables, free or bound, are among $x$ and $y$ is not [decidable](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

The formulas are built from predicate letters of any arity applied to individual variables, with $\wedge$, $\neg$, $\Box$ and $\forall$; they contain no constants, function symbols or equality. The page assumes that $x$ and $y$ are two fixed distinct individual variables, and that formulas are coded by natural numbers by a coding computable in both directions.

## Remarks

By the source's Theorem 2, no algorithm decides the two-variable fragment of $\mathbf{Q}^eL$ when the propositional modal logic $L$ has a Kripke frame in which some point has infinitely many successors (p. 6). Here $\mathbf{Q}^eL$ consists of the formulas that hold in all first-order Kripke models $\mathfrak{M} = (\mathfrak{F}, \Delta, \delta, I)$ with expanding domains over frames $\mathfrak{F}$ that validate $L$, and a point $w$ of a Kripke frame $(W, R)$ has infinitely many successors when $wRv$ for all $v$ in some infinite set $V \subseteq W$ (p. 6). After the proof of Theorem 2 the source observes that the same argument covers constant domains, a case that [9] had settled through a harder reduction, and that a satisfiability question over expanding domains can always be turned into one over constant domains, with a pointer to [8] (p. 7); in its introduction, Theorem 2 answers a question that [9] had left open after treating the constant-domain case (p. 2). For intuitionistic logic it lets the two-variable fragment consist of the formulas of $\mathbf{QInt}$ in which at most two individual variables occur, free or bound (p. 3). The page reads the source's constant-domain modal logics as the logics $\mathbf{Q}^cL$, in which all worlds share one domain, as they do in the model built in the proof, where $\Delta = \mathbb{N} \times \mathbb{N}$ and $\delta(w) = \Delta$ for every world $w$ (p. 7), and it defines the two-variable fragment of $\mathbf{Q}^cL$ in the same way. The page adds the assumption on the two variables and the coding.

D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev write of the two-variable fragments of quantified $L$ with expanding domains that, by [23], they are undecidable for every $L$ with a frame in which some point has infinitely many successors, and that [12] had earlier done the constant-domain case (Section 6, item 2, p. 266), where [23] is the source and [12] is the paper of D. M. Gabbay and V. B. Shehtman cited below.

The source's claims beyond the statement above. The source credits Gabbay and Shehtman [9] with showing that the two-variable fragment becomes undecidable when first-order intuitionistic logic is extended by $\forall x\, (P(x) \vee q) \to \forall x\, P(x) \vee q$, the axiom it calls the *constant domain principle* (p. 1). The paper of Gabbay and Shehtman was not read.

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](quantified-modal-logic-ql.md) (the predicate syntax, not derivability in that calculus)
- [First-order modal logics of single Kripke frames](first-order-modal-logics-of-linear-frames.md)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Global validity in a Kripke model](../kripke-semantics/valid.md)
- [Modal formulas](../kripke-semantics/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The quadrant tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Quadrant tiling is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/not.md)
- [Two-variable quantified modal logics with expanding domains are undecidable](two-variable-quantified-modal-logics-with.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://kuag19.github.io/homepage/expfo.pdf>, whose page numbers (1–11) are used: Section 1, pp. 1–2 (the results of Gabbay and Shehtman), Section 2, p. 3 (the two-variable fragment), and Section 3, pp. 5–7 (first-order Kripke models with expanding domains, $\mathbf{Q}^eL$, points with infinitely many successors, Theorem 2 with its proof, and the remark after it).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Non-primitive recursive decidability of products of modal logics with expanding domains", *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, doi:[10.1016/j.apal.2006.01.001](https://doi.org/10.1016/j.apal.2006.01.001); read in the published version (full text on the publisher's article page, open archive), whose page numbers are used: Section 6, item 2, p. 266.
- D. M. Gabbay and V. B. Shehtman, "Undecidability of modal and intermediate first-order logics with two individual variables", *Journal of Symbolic Logic* 58(3):800–823, 1993, doi:[10.2307/2275098](https://doi.org/10.2307/2275098): the original source for constant domains, cited by both sources above; not read.
