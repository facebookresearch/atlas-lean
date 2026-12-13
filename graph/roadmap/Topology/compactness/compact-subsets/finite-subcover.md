# Compactness by finite subcovers

Let $K\subseteq X$, with $X$ a topological space. The set $K$ is compact if and only if, for every family $(U_i)_{i\in I}$ of open subsets of $X$ with $K\subseteq\bigcup_{i\in I}U_i$, there is a finite $F\subseteq I$ such that $K\subseteq\bigcup_{i\in F}U_i$. The index set may be taken in the same universe as $X$. For $K=\varnothing$, the empty subfamily suffices.

## Sources

- James R. Munkres, *Topology*, 2nd ed. (2000), §26, Lemma 26.1. See also [Gardner, §26, p. 4](https://faculty.etsu.edu/gardnerr/5357/notes/Munkres-26.pdf#page=4).
- [`isCompact_iff_finite_subcover`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Compactness/Compact.lean#L385 "isCompact_iff_finite_subcover"), indexed open-cover characterization.
