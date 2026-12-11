# Section of a rectangle at a fixed first coordinate

Let $A\subseteq X$, $B\subseteq Y$ and $a\in X$. Deciding membership of $a$ in $A$, the subset $\{y\in Y:(a,y)\in A\times B\}$ is $B$ if $a\in A$ and is empty otherwise.

## Sources

- Sheldon Axler, [*Measure, Integration & Real Analysis*](https://measure.axler.net/), §5A, 5.5, p. 118.
- [Mathlib, `Set.mk_preimage_prod_right_eq_if`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Prod.lean#L199-L200).
