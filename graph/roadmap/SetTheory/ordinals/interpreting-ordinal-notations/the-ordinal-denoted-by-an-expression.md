# The ordinal denoted by an expression

An ordinal notation is either zero or a node with an exponent notation $e$, a positive natural coefficient $n$, and a tail notation $t$. Its interpretation takes values in the ordinals of Lean's lowest universe and sends zero to zero and sends the node to $\omega^{E} n+T$, where $E$ and $T$ are the interpretations of $e$ and $t$.

## Sources

- Mathlib, [`ONote.repr`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Ordinal/Notation.lean#L70 "ONote.repr").
