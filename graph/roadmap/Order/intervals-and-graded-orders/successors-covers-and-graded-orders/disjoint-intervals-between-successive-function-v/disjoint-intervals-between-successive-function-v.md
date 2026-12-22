# Disjoint intervals between successive function values

Let $I$ be a linear order with successor $s$, the least point strictly above an index when the index is not maximal, and the index itself otherwise. Let $f:I\to P$ preserve weak inequalities, with $P$ a preorder. The intervals $\{y\in P:f(i)<y\le f(s(i))\}$, indexed by $i\in I$, are pairwise disjoint.

## Sources

- Mathlib, [`Monotone.pairwise_disjoint_on_Ioc_succ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/SuccPred/IntervalSucc.lean#L93 "Monotone.pairwise_disjoint_on_Ioc_succ").
