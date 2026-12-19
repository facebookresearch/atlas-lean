# Chains of adjacent list entries

For a relation $R$, a list with head $a$ and tail $l$ is an $R$-chain exactly when $l$ is empty, or $l$ has a head $b$ with $R(a,b)$ and is itself an $R$-chain.

## Sources

- Mathlib, [`List.isChain_cons_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Chain.lean#L43 "List.isChain_cons_iff").
