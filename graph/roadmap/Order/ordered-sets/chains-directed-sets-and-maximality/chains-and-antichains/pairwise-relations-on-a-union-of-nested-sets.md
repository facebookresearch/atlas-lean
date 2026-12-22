# Pairwise relations on a union of nested sets

Let $R$ be a binary relation on a type $X$ and $C$ a family of subsets of $X$ totally ordered by inclusion. A subset has the pairwise property for $R$ if $x\mathrel{R}y$ for every ordered pair of distinct members $x,y$. The union of $C$ has this property if and only if every member of $C$ does, including when $C$ is empty.

## Sources

- Mathlib, [`IsChain.pairwise_sUnion`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Preorder/PairwiseChain.lean#L38 "IsChain.pairwise_sUnion").
