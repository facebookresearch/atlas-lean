# When an indexed supremum is strictly above the least element

Let $L$ be a [complete lattice](../complete-lattice.md) with least element $\bot$. For any index set $I$ and family $s:I\to L$,

$$
\bot<\bigvee_{i\in I}s(i)\quad\Longleftrightarrow\quad
\exists i\in I,\ \bot<s(i).
$$

Here $\bigvee$ denotes the supremum of the family. The index set may be empty.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [`bot_lt_iSup`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/CompleteLattice/Basic.lean#L354-L355).
