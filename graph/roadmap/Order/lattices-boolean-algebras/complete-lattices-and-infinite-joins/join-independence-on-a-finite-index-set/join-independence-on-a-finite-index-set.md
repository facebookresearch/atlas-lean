# Join independence on a finite index set

Let $I$ be a type, $S$ a finite subset of $I$, and $f:I\to L$ a family in a lattice $L$ with a least element. The family is join-independent on $S$ if for every subset $T$ of $S$ and every $i\in S$ outside $T$, the meet of $f(i)$ with the join of all $f(j)$ for $j\in T$ is the least element. The empty join is the least element.

## Sources

- Mathlib, [`Finset.SupIndep`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SupIndep.lean#L63 "Finset.SupIndep").
