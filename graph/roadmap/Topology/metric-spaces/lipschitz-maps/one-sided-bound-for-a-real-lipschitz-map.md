# One-sided bound for a real Lipschitz map

Let $(E,d)$ be a pseudometric space, let $K\ge0$ be real and let $f:E\to\mathbb R$ satisfy $|f(x)-f(y)|\le Kd(x,y)$ for all $x,y\in E$. Then for all $x,y\in E$,

$$
f(x)\le f(y)+K d(x,y).
$$

## Sources

- Mathlib, [`LipschitzWith.le_add_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Lipschitz.lean#L90-L92).
