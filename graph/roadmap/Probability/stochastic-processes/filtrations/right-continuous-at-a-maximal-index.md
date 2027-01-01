# The right-continuous version of a filtration at a maximal index

Let $I$ be a partially ordered set and $(\mathcal F_j)_{j\in I}$ an increasing family of
sub-σ-algebras of a measurable space $(\Omega,\mathcal A)$. For $j\in I$, set
$\mathcal F^+_j=\bigcap_{k>j}\mathcal F_k$ if every neighbourhood of $j$ in the order
topology contains a point strictly greater than $j$. Otherwise set $\mathcal F^+_j=\mathcal F_j$.

If $i\in I$ is maximal, meaning that there is no $k\in I$ with $k>i$, then
$\mathcal F^+_i=\mathcal F_i$.

## Sources

- The mathlib Community, *mathlib4*, [`MeasureTheory.Filtration.rightCont`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L271-L287) and [`MeasureTheory.Filtration.rightCont_eq_of_isMax`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L309-L312).
