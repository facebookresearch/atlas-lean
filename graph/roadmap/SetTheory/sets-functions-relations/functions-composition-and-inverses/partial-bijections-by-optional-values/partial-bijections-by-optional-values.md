# Partial bijections by optional values

For types $A$ and $B$, a partial bijection in this representation consists of a map from $A$ to optional values of $B$ and a map back from $B$ to optional values of $A$. For every $a$ and $b$, the forward map returns $b$ at $a$ exactly when the backward map returns $a$ at $b$.

## Sources

- Mathlib, [`PEquiv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Basic/PEquiv.lean#L52 "PEquiv").
