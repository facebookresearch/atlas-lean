# Two-variable quantified modal logics with constant domains are undecidable if a frame for $L$ has a point with infinitely many successors

Let $L$ be a propositional modal logic, whose members are [modal formulas](../kripke-semantics/formula.md), and call a [Kripke frame](../kripke-semantics/kripke-model.md) $(W, R)$ a *frame for $L$* when every formula of $L$ is valid on it, that is, [globally valid](../kripke-semantics/valid.md) in every model on $(W, R)$. Suppose that some frame $(W, R)$ for $L$ contains a point with infinitely many successors: there are a point $w \in W$ and an infinite set $V \subseteq W$ such that $wRv$ for every $v \in V$. Let $\mathbf{Q}^cL$ be the set of formulas of the [quantified modal language](quantified-modal-logic-ql.md) that belong to the [constant-domain logic $\mathbf{L}_c(W', R')$](first-order-modal-logics-of-linear-frames.md) of every frame $(W', R')$ for $L$: the formulas true at every world, under every assignment into the domain, of every model on every predicate frame over $(W', R')$ whose worlds all have one and the same nonempty domain. Then the two-variable fragment of $\mathbf{Q}^cL$ is undecidable: the set of formulas of $\mathbf{Q}^cL$ whose individual variables, free or bound, are among $x$ and $y$ is not [decidable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

The formulas are built from predicate letters of any arity applied to individual variables, with $\wedge$, $\neg$, $\Box$ and $\forall$; they contain no constants, function symbols or equality. The page assumes that $x$ and $y$ are two fixed distinct individual variables, and that formulas are coded by natural numbers by a coding computable in both directions.

## Remarks

The source states: "Theorem 2. Let $L$ be any propositional modal logic having a Kripke frame that contains a point with infinitely many successors. Then the two-variable fragment of $\mathbf{Q}^eL$ is undecidable." (p. 6), where "Given a propositional modal logic $L$, denote by $\mathbf{Q}^eL$ the set of all formulas that are true in every first-order Kripke model $\mathfrak{M} = (\mathfrak{F}, \Delta, \delta, I)$ with expanding domains such that $\mathfrak{F}$ is a frame for $L$ (i.e., validates all formulas in $L$)." (p. 6), and "Say that a Kripke frame $(W, R)$ contains a point with infinitely many successors if there exist a point $w \in W$ and an infinite subset $V \subseteq W$ such that $wRv$ holds for every $v \in V$." (p. 6). After the proof of Theorem 2 it states: "Note that the proof above also goes through for modal logics with constant domains which were shown to be undecidable in [9] with the help of a more involved reduction. (In fact, satisfiability in models with expanding domains is always reducible to satisfiability in models with constant domains; see, e.g., [8].)" (p. 7), and its introduction says of Theorem 2: "This answers an open question from [9], where the same result for first-order modal logics with *constant* domains was obtained." (p. 2). For intuitionistic logic it defines the two-variable fragment as "the collection of those formulas from $\mathbf{QInt}$ that contain only two (bound or free) individual variables" (p. 3). The page reads "modal logics with constant domains" as the logics $\mathbf{Q}^cL$, whose worlds share one domain as in the model of the proof ("$\Delta = \mathbb{N} \times \mathbb{N}$" and "$\delta(w) = \Delta$", p. 7), and the two-variable fragment of $\mathbf{Q}^cL$ by the same definition. The page adds the assumption on the two variables and the coding.

D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev write of the two-variable fragments of quantified $L$ with expanding domains: "According to [23], these first-order modal logic fragments are actually undecidable, whenever $L$ has a frame containing a point with infinitely many successors. (For the constant domain case this was proved in [12].)" (Section 6, item 2, p. 266), where [23] is the source and [12] is the paper of D. M. Gabbay and V. B. Shehtman cited below.

The source's claims beyond the statement above. "Gabbay and Shehtman [9] proved undecidability of the two-variable fragment of first-order intuitionistic logic extended with the axiom $\forall x\, (P(x) \vee q) \to \forall x\, P(x) \vee q$, known as the *constant domain principle*." (p. 1). The paper of Gabbay and Shehtman was not read.

## Depends on

- [Quantified modal logic $\mathbf{Q}L$](quantified-modal-logic-ql.md) (the predicate syntax, not derivability in that calculus)
- [First-order modal logics of single Kripke frames](first-order-modal-logics-of-linear-frames.md)
- [Kripke model](../kripke-semantics/kripke-model.md)
- [Global validity in a Kripke model](../kripke-semantics/valid.md)
- [Modal formulas](../kripke-semantics/formula.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The quadrant tiling problem](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Quadrant tiling is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [The tiling problem is undecidable](../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)
- [Two-variable quantified modal logics with expanding domains are undecidable](two-variable-quantified-modal-logics-with.md)

## Sources

- R. Kontchakov, A. Kurucz and M. Zakharyaschev, "Undecidability of first-order intuitionistic and modal logics with two variables", *Bulletin of Symbolic Logic* 11(3):428–438, 2005, doi:[10.2178/bsl/1122038996](https://doi.org/10.2178/bsl/1122038996); read in the authors' copy at <https://kuag19.github.io/homepage/expfo.pdf>, whose page numbers (1–11) are used: Section 1, pp. 1–2 (the results of Gabbay and Shehtman), Section 2, p. 3 (the two-variable fragment), and Section 3, pp. 5–7 (first-order Kripke models with expanding domains, $\mathbf{Q}^eL$, points with infinitely many successors, Theorem 2 with its proof, and the remark after it).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Non-primitive recursive decidability of products of modal logics with expanding domains", *Annals of Pure and Applied Logic* 142(1–3):245–268, 2006, doi:[10.1016/j.apal.2006.01.001](https://doi.org/10.1016/j.apal.2006.01.001); read in the published version (full text on the publisher's article page, open archive), whose page numbers are used: Section 6, item 2, p. 266.
- D. M. Gabbay and V. B. Shehtman, "Undecidability of modal and intermediate first-order logics with two individual variables", *Journal of Symbolic Logic* 58(3):800–823, 1993, doi:[10.2307/2275098](https://doi.org/10.2307/2275098): the original source for constant domains, cited by both sources above; not read.
