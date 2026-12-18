# The spatio-temporal logics PTL∘S4u and PTL□×S4u are undecidable

Satisfiability stays undecidable for the fragments of PTL × S4u in which terms may use only the next-time operator, or only "always in the future" and "always in the past", over the integers, the natural numbers or finite flows of time.

**Theorem (Gabelaia, Kontchakov, Kurucz, Wolter and Zakharyaschev).** For the logics of the page on [topological temporal models](../model.md):

1. the satisfiability problem for $\mathrm{PTL} \circ \mathrm{S4}_u$ formulas in tt-models based on the flows of time $(\mathbb N, <)$ or $(\mathbb Z, <)$ is undecidable, and it is undecidable as well for tt-models satisfying the finite state assumption or based on arbitrary finite flows of time (Theorem 3.6 of the source);
2. the satisfiability problem for $\mathrm{PTL}_\Box \times \mathrm{S4}_u$ formulas in tt-models, with or without the finite state assumption, based on the flows of time $(\mathbb N, <)$ or $(\mathbb Z, <)$ is undecidable, and it is undecidable as well for tt-models based on arbitrary finite flows of time (Theorem 3.7).

The proofs show that both statements already hold for the future fragments of the two languages. In $\mathrm{PTL} \circ \mathrm{S4}_u$ the state of a region can only be compared at boundedly many time points, and $\mathrm{PTL} \circ \mathrm{S4}_u$ formulas do not distinguish arbitrary tt-models from those based on Aleksandrov topological spaces; still the interaction of $\bigcirc$ with the interior operator suffices for undecidability.

## Depends on

- [Model](../model.md)
- [Satisfies](../satisfies.md)
- [In Fragment](../in-fragment-2.md)
- [Finite State](../finite-state.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on


- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Next-time term formulas retain satisfiability over Aleksandrov spaces](next-fragment-aleksandrov-satisfiability.md)
- [Striped closure detects a change of stripe along a spatial path](striped-closure-relational-reading.md)
- [Pair markers select one index at each step before the comparison time](pcp-range-pair-index-sequence.md)

## Expansion

The linked lemmas cover the same-flow Aleksandrov transfer from Lemma B.1(ii), the striped-closure calculation, and the extraction of pair indices along the uninterrupted marked range. The remaining steps for Theorem 3.6 are the computable construction of the future-fragment formula, the path-length and word-label arguments that recover a PCP solution from a satisfying model, and the construction of a finite-state satisfying model from a solution. The treatment of integer time and the equivalence with satisfiability over arbitrary finite flows also remain outside these lemmas. For Theorem 3.7, the future-box replacements and both directions of their PCP correctness argument remain separate, including the natural-number and integer cases with and without the finite state assumption and the case of arbitrary finite flows. The decidability contrast likewise remains separate: Section 3.3 restricts variables to regular closed sets and limits the interaction of the spatial and temporal constructors, for example in the decidable logic of Theorem 3.8.

## Sources

- D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining spatial and temporal logics: expressiveness vs. complexity", *Journal of Artificial Intelligence Research* 23:167–243, 2005, <https://doi.org/10.1613/jair.1537>; read in the open-access author copy at <https://kuag19.github.io/homepage/gkkwz.pdf>: Section 3.2 (the fragments, Lemma B.1 as cited there, Theorems 3.6 and 3.7) and Appendix B.2.
