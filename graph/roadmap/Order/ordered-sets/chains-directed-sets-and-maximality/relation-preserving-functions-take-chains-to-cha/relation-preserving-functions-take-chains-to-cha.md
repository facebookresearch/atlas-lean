# Relation-preserving functions take chains to chains

Let $r$ be a binary relation on a type $X$ and $s$ one on $Y$. A chain is a subset in which each pair of distinct elements is related in at least one direction. Suppose $f:X\to Y$ satisfies $s(f(x),f(y))$ whenever $r(x,y)$ holds. For each $r$-chain $C$, its image $f(C)$ is an $s$-chain. No injectivity, transitivity or nonemptiness is assumed.

## Sources

- Mathlib, [`IsChain.image_of_map_rel`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Preorder/Chain.lean#L97 "IsChain.image_of_map_rel").
