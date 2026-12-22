# Distinct representatives of a family of finite sets

Let $(A_i)_{i\in I}$ be a family of finite subsets of a set $X$ with decidable equality. There is an injective map $f:I\to X$ with $f(i)\in A_i$ for every $i$ if and only if, for every finite $J\subseteq I$, the union of the sets $A_i$ with $i\in J$ has at least as many elements as $J$. The index set $I$ need not be finite. When $I$ is empty the empty map works; if any $A_i$ is empty, the singleton test at $i$ fails.

Source: Mathlib, [`Finset.all_card_le_biUnion_card_iff_exists_injective`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Hall/Basic.lean#L116 "Finset.all_card_le_biUnion_card_iff_exists_injective").
