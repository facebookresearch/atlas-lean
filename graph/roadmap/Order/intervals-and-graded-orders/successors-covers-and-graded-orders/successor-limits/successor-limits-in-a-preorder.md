# Successor limits in a preorder

Let $P$ be a preorder. A point $a\in P$ is a successor limit if it is not minimal and it covers no point: there is no $b<a$ for which the open interval $\{x:b<x<a\}$ is empty. Minimal means having no strictly smaller point.

## Sources

- Mathlib, [`Order.IsSuccLimit`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/Limit.lean#L80 "Order.IsSuccLimit").
