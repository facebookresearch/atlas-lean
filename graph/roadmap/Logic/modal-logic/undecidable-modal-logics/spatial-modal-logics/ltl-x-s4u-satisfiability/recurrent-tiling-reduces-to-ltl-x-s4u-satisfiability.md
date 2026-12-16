# The recurrent tiling problem reduces to satisfiability of LTL × S4u formulas over the natural numbers

Let the spatial variables be $p_0, p_1, p_2, \dots$, and let $\mathrm{LTL} \times \mathrm{S4}_u$ be the set of [spatio-temporal formulas](../../formula.md) over them that [belong](../../in-fragment-2.md) to the [fragment](../../fragment.md) `future`: their [terms](../../term.md) are built from the variables with complement, intersection, the interior operator and the temporal operators next, always in the future, eventually in the future and until, and the formulas from the tests that a term covers the whole space with negation, conjunction and the same four temporal operators. An $\mathrm{LTL} \times \mathrm{S4}_u$ formula is *satisfiable over $(\mathbb N, <)$* when it is [true](../../satisfies.md) at some time point of some [topological temporal model](../../model.md) whose flow of time is $(\mathbb N, <)$ and whose space is a nonempty [topological space](../../../../../Topology/topological-spaces/topological-space.md), as on the page on [satisfiability over the natural numbers](../../nat-satisfiable.md).

Then the [recurrent tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurrent-tiling-problem.md) is [many-one reducible](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to satisfiability of $\mathrm{LTL} \times \mathrm{S4}_u$ formulas over $(\mathbb N, <)$: there is a computable function that sends each instance $(\Theta, t_0)$, a finite set $\Theta$ of tile types and a tile type $t_0 \in \Theta$, to an $\mathrm{LTL} \times \mathrm{S4}_u$ formula $\varphi_{\Theta, t_0}$ that is satisfiable over $(\mathbb N, <)$ if and only if $\Theta$ has a tiling of $\mathbb N \times \mathbb N$ in which $t_0$ occurs infinitely often on the wall $\{(0, j) : j \in \mathbb N\}$.

The page assumes that the colours of tile types are natural numbers, and that the instances of the recurrent tiling problem and the $\mathrm{LTL} \times \mathrm{S4}_u$ formulas are coded by natural numbers through codings computable in both directions: the code of an instance or formula is computable from it, and from a number one can compute whether it codes one and, if it does, which.

## Remarks

The source says that the proof of its Theorem 1.20, the $\Sigma^1_1$-completeness of satisfiability of $\mathrm{LTL} \times \mathrm{S4}_u$ formulas in tt-models, reduces the recurrent tiling problem, which it calls $\Sigma^1_1$-complete, and refers for this to Gabelaia, Kurucz, Wolter and Zakharyaschev, *Products of 'transitive' modal logics*; it adds that the spatial terms of that proof are not restricted to connected sets (Section 6.1, p. 42 of the copy read). It gives neither the reduction nor a definition of the recurrent tiling problem. The page takes the problem as in the paper the source refers to, which states it in the proof of its Theorem 4 and calls it $\Sigma^1_1$-complete, citing its reference [17]: an instance is a finite collection $\Theta$ of tile types with one type $t_0 \in \Theta$ singled out, and the question is whether $\Theta$ tiles the $\omega \times \omega$ grid with $t_0$ at infinitely many cells of the wall (p. 24 of the authors' copy). The page adds the codings and states the reduction as a many-one reduction.

## Depends on

- [The recurrent tiling problem](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurrent-tiling-problem.md)
- [Model](../../model.md)
- [Satisfies](../../satisfies.md)
- [Nat Satisfiable](../../nat-satisfiable.md)
- [Formula](../../formula.md)
- [Term](../../term.md)
- [Fragment](../../fragment.md)
- [In Fragment](../../in-fragment-2.md)
- [Topological space](../../../../../Topology/topological-spaces/topological-space.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

The survey names this reduction in one sentence after its Theorem 1.20 (Section 6.1, p. 42 of the copy read) and refers to the products paper, but no source read prints a reduction of the recurrent tiling problem to satisfiability of $\mathrm{LTL} \times \mathrm{S4}_u$ formulas in tt-models over $(\mathbb N, <)$. The products paper's reduction (its Theorem 4, p. 8, proved on pp. 24–27 of the authors' copy) is to satisfiability in Kripke complete bimodal logics containing $[\mathbf{K4}, \mathbf{DisK4.3}]$ that have an $\infty$-chessboard among their Kripke frames; its formula $\Psi_{\Theta, t_0}$ contains $\varphi_\infty$, which is satisfiable in a rooted frame for $[\mathbf{K4}, \mathbf{K4}]$ exactly when the frame is an $\infty$-chessboard ((8), p. 8). The paper notes that a product is not an $\infty$-chessboard if one of its components is infinite, has finite width, meaning that for some fixed $n < \omega$ none of its antichains has more than $n$ points, and has no infinite descending chain, as is the case for the infinite ascending chain $(\omega, <)$ (p. 7), and its frames are Kripke frames, while a tt-model may be based on any topological space. A good expansion states, from a source that prints them, the formula $\varphi_{\Theta, t_0}$ and the two directions of the reduction as pages. Leads: the products paper's remark that for products of two linear orders a formula can generate the diagonal of the grid forwards, whereas its $\varphi_\infty$ generates it backwards (Section 6, p. 28, referring to its references [35], [31] and [11]), and the survey's statement that its Theorem 1.33, the $\Sigma^1_1$-completeness of the combination of LTL with the distance logic $\mathcal{MS}_{\le}$, follows from a nearly direct encoding of recurring tilings, for which it points to the proof of Theorem 11.1 of Gabbay, Kurucz, Wolter and Zakharyaschev's *Many-Dimensional Modal Logics* (Section 7, p. 51 of the copy read).

## Sources

- R. Kontchakov, A. Kurucz, F. Wolter and M. Zakharyaschev, "Spatial logic + temporal logic = ?", in M. Aiello, I. Pratt-Hartmann and J. van Benthem (eds.), *Handbook of Spatial Logics*, Springer, 2007, pp. 497–564, <https://doi.org/10.1007/978-1-4020-5587-4_9>; read in the authors' copy at <https://kuag19.github.io/homepage/st.pdf>, whose section and theorem numbers and pages are used: Section 6.1, pp. 39–42 (tt-models, the language $\mathrm{LTL} \times \mathrm{S4}_u$, and the remark after Theorem 1.20 on its proof), and Section 7, p. 51 (Theorem 1.33).
- D. Gabelaia, A. Kurucz, F. Wolter and M. Zakharyaschev, "Products of 'transitive' modal logics", *Journal of Symbolic Logic* 70(3):993–1021, 2005, <https://doi.org/10.2178/jsl/1122038925>, the paper the first source refers to for the reduction, and the source of the definition of the problem; read in the authors' copy at <https://kuag19.github.io/homepage/prod.pdf>, whose pages are used: p. 7 ($\infty$-chessboards), p. 8 (Theorem 4 and the formula $\varphi_\infty$), proof of Theorem 4, pp. 24–27 (the recurrent tiling problem and the reduction), and Section 6, p. 28.
