# Reaching comparable points by successor steps

Let $P$ be a preorder with an order successor operation $s$, giving the next point when there is one and fixing a maximal point up to equivalence in the preorder. The successor-Archimedean condition requires that whenever $a\le b$ in $P$, some natural number $n$ satisfies $s^n(a)=b$, where the exponent denotes iteration and zero iterations leave $a$ unchanged.

## Sources

- Mathlib, [`IsSuccArchimedean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/Archimedean.lean#L27 "IsSuccArchimedean").
