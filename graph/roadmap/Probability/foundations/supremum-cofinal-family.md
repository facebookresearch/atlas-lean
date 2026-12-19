# Supremum over a cofinal family of indices

Let $T$ be a preordered set, $L$ a complete lattice, and $F:T\to L$ increasing in the weak sense:
$F(s)\le F(t)$ whenever $s\le t$. Let $u:I\to T$ be any family cofinal in $T$, meaning that for each
$t\in T$ there is an $i\in I$ with $t\le u(i)$. Then

$$
\sup_{i\in I} F(u(i))=\sup_{t\in T} F(t).
$$

## Sources

- [Mathlib, `Monotone.iSup_comp_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/CompleteLattice/Basic.lean#L346-L348).
