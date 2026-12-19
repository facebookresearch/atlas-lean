# A bound from a countable family of sets

Let \(X\) be a type, \(a\) a cardinal in its universe, and \(F\) a proper filter on a countable index type \(I\). For each \(i\in I\), let \(S_i\subseteq X\). Suppose that for every \(x\in X\), the set \(\{i\in I:x\in S_i\}\) belongs to \(F\). If every \(S_i\) has cardinality at most \(a\), then \(X\) has cardinality at most \(a\).

## Sources

- Mathlib, [`Cardinal.mk_le_of_countable_eventually_mem`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/CountableCover.lean#L89 "Cardinal.mk_le_of_countable_eventually_mem").
