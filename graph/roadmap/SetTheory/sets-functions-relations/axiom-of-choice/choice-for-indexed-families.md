# Axiom of choice for indexed families of sets

Let $I$ be a set and, for each $i\in I$, let $A_i$ be a subset of a set
$X_i$. There exists a function $f$ on $I$ with $f(i)\in A_i$ for every
$i\in I$ if and only if every $A_i$ is nonempty. The index set may be
empty, in which case the empty function meets the condition.

## Sources

- Mathlib, [`Set.univ_pi_nonempty_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Prod.lean#L656-L657), with the product membership condition in [`Set.mem_univ_pi`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Set/Operations.lean#L277-L283).
