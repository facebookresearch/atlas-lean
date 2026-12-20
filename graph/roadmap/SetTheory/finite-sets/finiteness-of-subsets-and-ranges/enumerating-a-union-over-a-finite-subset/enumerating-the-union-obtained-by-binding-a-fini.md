# Enumerating a union over a finite subset

Let $S$ be a finitely enumerated subset of a type $A$, and let $T_a$ be a subset of a type $B$ for each $a\in A$. Suppose equality in $B$ is decidable and $T_a$ is finitely enumerated for each $a\in S$. To enumerate the union over $a\in S$ of the sets $T_a$, enumerate $S$ and take the finite union of the corresponding fibre enumerations, counting repeated values only once.

## Sources

- Mathlib, [`Set.fintypeBind`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Finite/Monad.lean#L46 "Set.fintypeBind").
