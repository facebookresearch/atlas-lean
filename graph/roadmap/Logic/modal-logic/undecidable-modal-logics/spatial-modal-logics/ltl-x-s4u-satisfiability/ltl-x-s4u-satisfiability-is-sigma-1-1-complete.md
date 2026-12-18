# Satisfiability of LTL × S4u formulas over the natural numbers is Σ¹₁-complete

Let the spatial variables be $p_0, p_1, p_2, \dots$, and let $\mathrm{LTL} \times \mathrm{S4}_u$ be the set of [spatio-temporal formulas](../../formula.md) over them that [belong](../../in-fragment-2.md) to the [fragment](../../fragment.md) `future`. In such a formula the [terms](../../term.md) are built from the variables with complement, intersection, the interior operator and the temporal operators next, always in the future, eventually in the future and until, and the formula is built from the tests that a term covers the whole space with negation, conjunction and the same four temporal operators; the temporal operators refer to strictly later time points, next to the immediate successor. An $\mathrm{LTL} \times \mathrm{S4}_u$ formula is *satisfiable over $(\mathbb N, <)$* when it is [true](../../satisfies.md) at some time point of some [topological temporal model](../../model.md) whose flow of time is $(\mathbb N, <)$ and whose space is a nonempty [topological space](../../../../../Topology/topological-spaces/topological-space.md), as on the page on [satisfiability over the natural numbers](../../nat-satisfiable.md).

Then the set of $\mathrm{LTL} \times \mathrm{S4}_u$ formulas satisfiable over $(\mathbb N, <)$ is $\Sigma^1_1$-complete, for the class $\Sigma^1_1$ of the [analytical hierarchy](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) and hardness under many-one reductions as on the page on [the analytical class Σ¹₁](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): the set is in $\Sigma^1_1$, and every problem in $\Sigma^1_1$ many-one reduces to it.

The page assumes that $\mathrm{LTL} \times \mathrm{S4}_u$ formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes an $\mathrm{LTL} \times \mathrm{S4}_u$ formula and, if it does, the formula.

## Remarks

The source states, as its Theorem 1.20, that the set of $\mathrm{LTL} \times \mathrm{S4}_u$ formulas satisfiable in some tt-model is $\Sigma^1_1$-complete (Section 6.1, p. 42 of the copy read). It builds $\mathrm{LTL} \times \mathrm{S4}_u$ terms from spatial variables with complement, intersection, union, interior, closure and until, and formulas from inclusions $\tau_1 \sqsubseteq \tau_2$ between terms with negation, conjunction, disjunction and until; it defines always and eventually in the future and next, on terms and on formulas, as abbreviations through until (Section 4.1, p. 33, and Section 6.1, p. 40). Its tt-models pair a topological space, whose universe is nonempty (Section 3.1, p. 12), with a valuation that gives each spatial variable a set of points at each $n \in \mathbb N$; a formula is satisfiable when it holds at some time point of some tt-model (pp. 39–42). The page states the result for the fragment `future`, in which the source's union, closure, inclusion and disjunction are not primitive and its abbreviations are. The source defines neither a coding of formulas nor the reductions of $\Sigma^1_1$-completeness; the page adds the coding and many-one reductions.

The source's claims beyond the statement above. The source states, without proof, that satisfiability of $\mathrm{LTL} \times \mathrm{S4}_u$ terms, that is, whether a term denotes a nonempty set at some time point of some tt-model, is $\Sigma^1_1$-complete as well, and that an argument like the proof of its Theorem 1.20 shows this (Section 7, p. 52 of the copy read).

## Depends on

- [Model](../../model.md)
- [Satisfies](../../satisfies.md)
- [Nat Satisfiable](../../nat-satisfiable.md)
- [Formula](../../formula.md)
- [Term](../../term.md)
- [Fragment](../../fragment.md)
- [In Fragment](../../in-fragment-2.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Analytical hierarchy](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [The recurrent tiling problem reduces to satisfiability of LTL × S4u formulas over the natural numbers](recurrent-tiling-reduces-to-ltl-x-s4u-satisfiability.md)
- [The recurring tiling problem for the quadrant is Σ¹₁-complete](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurring-quadrant-tiling-is-sigma-1-1-complete.md)
- [Many-one reducibility is transitive](../../../../../TheoryOfComputation/degrees-and-hierarchies/many-one-reducible-trans.md)

## Expansion

The pages above give the hardness half of the theorem, through the [reduction of the recurrent tiling problem](recurrent-tiling-reduces-to-ltl-x-s4u-satisfiability.md), itself a node still to expand. The upper bound, that satisfiability of $\mathrm{LTL} \times \mathrm{S4}_u$ formulas over $(\mathbb N, <)$ is in $\Sigma^1_1$, has no page: the survey asserts it as part of its Theorem 1.20 (Section 6.1, p. 42 of the copy read) and gives no proof of it, and says that its omitted proofs are in the journal paper (p. 39). The journal paper proves only that satisfiability of $\mathrm{PTL} \times \mathrm{S4}_u$ formulas over $(\mathbb N, <)$ or $(\mathbb Z, <)$ is undecidable (its Theorem 3.3, p. 186, a corollary of its Theorem 3.6, Appendix B, p. 200), and states no $\Sigma^1_1$ bound. The products paper proves its upper bound only for product logics determined by products of countable Kripke frames: in the proof of its Corollary 4.1 it obtains the $\Pi^1_1$ upper bound from the remark that a step-by-step argument shows, for each pair $L_1$, $L_2$ it lists, that the product logic $L_1 \times L_2$ is determined by the class of products of a countable $L_1$-frame and a countable $L_2$-frame (p. 27 of the authors' copy). That covers neither the flow $(\mathbb N, <)$ itself nor topological spaces that are not Aleksandrov spaces, which the journal paper shows behave differently: a $\mathrm{PTL} \times \mathrm{S4}_u$ formula true in every Aleksandrov tt-model has a negation satisfiable over the real line (pp. 187–188). A good expansion links a page for the upper bound, from a source that proves it for tt-models over $(\mathbb N, <)$, and the reduction page once its own expansion is done. A lead for the upper bound is the page on [satisfiability over products of ω with difference frames](../../products-of-modal-logics/omega-times-difference-satisfiability-is-sigma.md), whose source writes satisfiability over $\omega \times W$ as a $\Sigma^1_1$ formula over $\omega$.

## Sources

- R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Spatial logic + temporal logic = ?", in M. Aiello, I. Pratt-Hartmann and J. van Benthem (eds.), *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, <https://doi.org/10.1007/978-1-4020-5587-4_9>; read in the authors' copy at <https://kuag19.github.io/homepage/st.pdf>, whose section and theorem numbers and pages are used: Section 3.1, p. 12 (topological spaces), Section 4.1, p. 33 (temporal abbreviations), Section 6.1, pp. 39–42 (omitted proofs, tt-models, the language $\mathrm{LTL} \times \mathrm{S4}_u$ and its semantics, satisfiability and Theorem 1.20), and Section 7, p. 52 (term satisfiability).
- D. Gabelaia, R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Combining spatial and temporal logics: expressiveness vs. complexity", *Journal of Artificial Intelligence Research* 23:167–243, 2005, <https://doi.org/10.1613/jair.1537>; read in the authors' copy at <https://kuag19.github.io/homepage/gkkwz.pdf>, which carries the journal's page numbers: Section 3.2, pp. 186–188 (Theorem 3.3 and the Aleksandrov example), and Appendix B, p. 200.
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Products of 'transitive' modal logics", *Journal of Symbolic Logic* 70(3):993–1021, 2005, <https://doi.org/10.2178/jsl/1122038925>; read in the authors' copy at <https://kuag19.github.io/homepage/prod.pdf>, whose pages are used: proof of Corollary 4.1, p. 27 (the upper bound for products of countable frames).
