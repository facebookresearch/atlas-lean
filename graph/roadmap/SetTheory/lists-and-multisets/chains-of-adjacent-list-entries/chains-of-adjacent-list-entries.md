# Chains of adjacent list entries

For a binary relation $R$, a list is an $R$-chain when $R(x,y)$ holds for every two adjacent entries $x,y$, in that order. The empty list is an $R$-chain. A list with head $a$ and tail $l$ is an $R$-chain exactly when $l$ is empty, or $l$ is itself an $R$-chain with first entry $b$ satisfying $R(a,b)$.

## Sources

- Mathlib, [`List.isChain_cons_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Chain.lean#L43 "List.isChain_cons_iff").
