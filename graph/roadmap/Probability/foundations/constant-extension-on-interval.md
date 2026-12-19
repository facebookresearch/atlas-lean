# Constant extension preserves a continuous map on its interval

Let $T$ be a linearly ordered set with the order topology, let $a,b\in T$ with $a\le b$, and let $E$ be a
topological space. For a continuous map $f:[a,b]\to E$, write $\widetilde f:T\to E$ for the continuous map

$$
\widetilde f(x)=f\bigl(\max\{a,\min\{b,x\}\}\bigr).
$$

For every $x\in[a,b]$, including when $a=b$, one has $\widetilde f(x)=f(x)$.

## Sources

- [Mathlib, `ContinuousMap.IccExtendCM_of_mem` and `ContinuousMap.IccExtendCM`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousMap/Interval.lean#L28-L53) and [`Set.projIcc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Interval/Set/ProjIcc.lean#L46-L48).
