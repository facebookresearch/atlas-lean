# Lower bounds pass to the infimum

Let $L$ be a conditionally complete lattice: every nonempty subset bounded below has a greatest lower bound, and every nonempty subset bounded above has a least upper bound.

Let $S\subseteq L$ be nonempty and $a\in L$. If $a\le b$ for every $b\in S$, then

$$
a\le \inf S.
$$

The element $a$ itself supplies the required lower bound. Conditional completeness alone does not specify the infimum of the empty set.

## Sources

- Mathlib, [`le_csInf`, the order dual of `csSup_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/ConditionallyCompleteLattice/Basic.lean#L92-L106), for [conditionally complete lattices](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/ConditionallyCompleteLattice/Defs.lean#L49-L53).
