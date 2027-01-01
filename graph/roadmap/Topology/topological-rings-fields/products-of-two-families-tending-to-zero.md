# Products of two families tending to zero

Let $M$ be a topological space with a jointly continuous multiplication and an element $0$ such that $0x=x0=0$ for every $x\in M$. The multiplication need not be associative or have a unit.

Let $I$ and $J$ be arbitrary sets and let $f:I\to M$ and $g:J\to M$. Suppose that for every neighbourhood $U$ of $0$, only finitely many $i\in I$ have $f(i)\notin U$ and only finitely many $j\in J$ have $g(j)\notin U$. Then for every neighbourhood $V$ of $0$, the set

$$
\{(i,j)\in I\times J : f(i)g(j)\notin V\}
$$

is finite. This includes finite or empty index sets.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [`tendsto_mul_cofinite_nhds_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Monoid.lean#L539-L548 "tendsto_mul_cofinite_nhds_zero").
