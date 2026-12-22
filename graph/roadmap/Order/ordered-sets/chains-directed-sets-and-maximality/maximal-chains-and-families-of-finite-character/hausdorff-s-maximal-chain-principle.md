# Hausdorff's maximal chain principle

Let $R$ be a binary relation on a type $X$. An $R$-chain is a subset in which each pair of distinct elements is related in at least one direction. For a chain admitting a strictly larger chain, choose such an extension as its successor; otherwise leave the set unchanged. Form the smallest family closed under this successor operation and arbitrary unions, including the empty union. The union of the whole family is an $R$-chain not properly contained in any other $R$-chain.

## Sources

- Mathlib, [`maxChain_spec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/CompleteLattice/Chain.lean#L107 "maxChain_spec").
