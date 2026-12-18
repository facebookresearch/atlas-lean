# Satisfiability of LTL□ × S4u is undecidable over finite flows of time and under the finite state assumption

Let the spatial variables be $p_0, p_1, p_2, \dots$, and let $\mathrm{LTL}_\Box \times \mathrm{S4}_u$ be the set of [spatio-temporal formulas](../../formula.md) over them that [belong](../../in-fragment-2.md) to the [fragment](../../fragment.md) `futureBoxes`: their [terms](../../term.md) are built from the variables with complement, intersection, the interior operator and the temporal operators always in the future and eventually in the future, and the formulas from the tests that a term covers the whole space with negation, conjunction and the same two temporal operators, which refer to strictly later time points.

**Theorem (Kontchakov, Kurucz, Wolter and Zakharyaschev).**

1. Satisfiability of $\mathrm{LTL}_\Box \times \mathrm{S4}_u$ formulas in finite tt-models is undecidable: whether a formula is [true](../../satisfies.md) at some time point of some [topological temporal model](../../model.md) whose [flow of time](../../flow.md) has finitely many time points is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).
2. Satisfiability of $\mathrm{LTL}_\Box \times \mathrm{S4}_u$ formulas in tt-models satisfying the finite state assumption is undecidable: whether a formula is true at some time point of some topological temporal model whose flow of time is $(\mathbb N, <)$, as on the page on [satisfiability over the natural numbers](../../nat-satisfiable.md), and in which each spatial variable takes only finitely many values ([finite variable state](../../finite-variable-state.md)) is not decidable by a multi-stack machine. By the [equivalence of the two finite state assumptions](../../finite-variable-state-iff-finite-state.md), these are the models in which each term takes only finitely many values ([finite state](../../finite-state.md)).

The spaces of these models are nonempty [topological spaces](../../../../../Topology/topological-spaces/topological-space.md). The page assumes that $\mathrm{LTL}_\Box \times \mathrm{S4}_u$ formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes an $\mathrm{LTL}_\Box \times \mathrm{S4}_u$ formula and, if it does, the formula.

## Remarks

The sources define no coding of formulas; the page adds it, and reads undecidability as undecidability by multi-stack machines.

## Depends on

- [Model](../../model.md)
- [Satisfies](../../satisfies.md)
- [Flow](../../flow.md)
- [Nat Satisfiable](../../nat-satisfiable.md)
- [Formula](../../formula.md)
- [Term](../../term.md)
- [Fragment](../../fragment.md)
- [In Fragment](../../in-fragment-2.md)
- [Finite Variable State](../../finite-variable-state.md)
- [Finite State](../../finite-state.md)
- [Finite Variable State iff finite State](../../finite-variable-state-iff-finite-state.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The survey states the theorem without proof and refers to the journal paper for its omitted proofs. The journal paper proves the corresponding Theorem 3.7, for the language $\mathrm{PTL}_\Box \times \mathrm{S4}_u$ that also has the past operator $\Box_P$ and over the flows of time $(\mathbb N, <)$, $(\mathbb Z, <)$ and arbitrary finite flows, in its Appendix B.2, by modifying the formula $\varphi_{A,P}$ that its proof of Theorem 3.6 builds from an instance of Post's correspondence problem using only future-time operators; it states that both theorems hold for the future fragments of their languages, which for Theorem 3.7 is the language of this page. A good expansion states the modified formula and its properties as pages: a solution of the instance makes the formula satisfiable in a tt-model over $(\mathbb N, <)$ with the finite state assumption and in one whose flow of time is finite, and a model over $(\mathbb N, <)$ or over a finite flow gives a solution. These pages can be shared with the expansion of the node on [the logics PTL∘S4u and PTL□×S4u](../ptl-next-and-box-fragments-of-ptl-x-s4u.md), which states Theorems 3.6 and 3.7 of the journal paper.

## Sources

- R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Spatial logic + temporal logic = ?", in M. Aiello, I. Pratt-Hartmann and J. van Benthem (eds.), *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, <https://doi.org/10.1007/978-1-4020-5587-4_9>; read in the authors' copy at <https://kuag19.github.io/homepage/st.pdf>, whose section and theorem numbers and pages are used: Section 4.1, p. 34 (the fragment $\mathrm{LTL}_\Box$), and Section 6.1, p. 39 (omitted proofs) and p. 43 (finite tt-models, the finite state assumption and Theorem 1.21).
- D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining spatial and temporal logics: expressiveness vs. complexity", *Journal of Artificial Intelligence Research* 23:167–243, 2005, <https://doi.org/10.1613/jair.1537>; read in the authors' copy at <https://kuag19.github.io/homepage/gkkwz.pdf>, which carries the journal's page numbers: Section 3.2, pp. 186–188 (the finite state assumption and Theorems 3.6 and 3.7), and Appendix B.2, pp. 203–208 (proofs of Theorems 3.6 and 3.7).
