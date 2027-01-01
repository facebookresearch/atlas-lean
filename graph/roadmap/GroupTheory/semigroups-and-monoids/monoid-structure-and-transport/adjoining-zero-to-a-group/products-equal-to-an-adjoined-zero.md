# Products equal to an adjoined zero

Let $S$ be a set with a binary operation, written as multiplication. On $S^0=S\sqcup\{0\}$ keep the original products and make the new element $0$ absorbing on both sides. For all $x,y\in S^0$,

$$
xy=0\quad\Longrightarrow\quad x=0\ \text{or}\ y=0.
$$

No associativity or identity is required. The zero here always means the new element, not any absorbing element of $S$. If $S$ is empty, $S^0$ consists of $0$ alone.

## Sources

- Mathlib, [`WithZero.instNoZeroDivisors`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L78), with the [extended multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/WithZero.lean#L64-L72) and the [meaning of no zero divisors](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/Defs.lean#L108-L113).
