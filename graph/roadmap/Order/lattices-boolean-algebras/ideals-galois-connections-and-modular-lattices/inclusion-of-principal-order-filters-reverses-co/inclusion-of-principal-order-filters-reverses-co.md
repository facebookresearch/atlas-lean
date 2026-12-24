# Inclusion of principal order filters reverses comparison of their generators

Let $P$ be a preorder. For $a\in P$, its principal order filter is $F_a=\{z\in P:a\le z\}$, ordered among filters by inclusion. For all $a,b\in P$, one has $F_b\subseteq F_a$ if and only if $a\le b$. Distinct elements equivalent in the preorder may generate the same filter.

## Sources

- Mathlib, [`Order.PFilter.principal_le_principal_iff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/PFilter.lean#L108 "Order.PFilter.principal_le_principal_iff").
