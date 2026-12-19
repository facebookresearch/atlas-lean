# Action on the product of a family of sets

Let $I$ be a set indexing a family of sets $X_i$ in a common universe, and let a monoid $M$ act on each $X_i$. On the Cartesian product $\prod_{i\in I} X_i$, the action of $m\in M$ takes a tuple $x$ to the tuple with $i$th coordinate $m\cdot x_i$. The identity and multiplication act according to the corresponding laws in each coordinate. This includes the empty family.

Source: Mathlib, [`Pi.mulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Pi.lean#L98 "Pi.mulAction").
