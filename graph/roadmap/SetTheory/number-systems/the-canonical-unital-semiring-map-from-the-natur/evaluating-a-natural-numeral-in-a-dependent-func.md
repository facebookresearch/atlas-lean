# Evaluating a natural numeral in a dependent function type

For each member $i$ of an index type $I$, let $A_i$ be a type with a chosen interpretation of natural numbers. Given $n\in\mathbb N$ and $i\in I$, evaluating the interpretation of $n$ in the type of sections at $i$ gives the interpretation of $n$ in $A_i$. The assertion has no instances to check when $I$ is empty.

## Sources

- Mathlib, [`Pi.natCast_apply`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Nat/Cast/Pi.lean#L32 "Pi.natCast_apply").
