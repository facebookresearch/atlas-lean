# Cox-Durrett shape theorem for first-passage percolation

In first-passage percolation, the set reached by time $t$, scaled by $t$, converges to a deterministic convex set under a sharp moment condition.

**Theorem (Cox–Durrett shape theorem).** Let $d\ge2$ and assign i.i.d. nonnegative passage times $(t_e)$ to the nearest-neighbour edges of $\mathbb Z^d$ with $\Pr(t_e=0)<p_c(\mathbb Z^d)$. For $x,y\in\mathbb Z^d$ let $T(x,y)$ be the infimum of $\sum_{e\in\gamma}t_e$ over lattice paths $\gamma$ from $x$ to $y$, and let $B(t)=\{x+u:x\in\mathbb Z^d,\ T(0,x)\le t,\ u\in[-\tfrac12,\tfrac12]^d\}$. If $\mathbb E\bigl[\min(t_1,\dots,t_{2d})^d\bigr]<\infty$, where $t_1,\dots,t_{2d}$ are independent copies of $t_e$, then there is a deterministic compact convex set $B_0$ with nonempty interior, symmetric under the lattice symmetries, such that for every $\varepsilon\in(0,1)$, almost surely,

$$(1-\varepsilon)B_0\subseteq\frac{B(t)}{t}\subseteq(1+\varepsilon)B_0\quad\text{for all sufficiently large }t.$$

If the moment condition fails, then $\limsup_{x\to\infty}T(0,x)/|x|=\infty$ almost surely.

## Expansion

Prove existence of the time constant in each rational direction by Kingman's subadditive ergodic theorem applied to passage times along multiples of a lattice vector, and extend to a norm on R^d. Show positivity of the norm when the atom at zero is below p_c by comparison with subcritical percolation of zero-time edges. Upgrade directional convergence to uniform convergence over directions using the moment condition, which controls the passage time to all neighbours of a vertex, and prove necessity of the moment condition by a Borel-Cantelli argument.

## Depends on

- [Planar first-passage metric and time constant](../planar-first-passage/planar-passage-time-and-time-constant.md)
- [Limit Shape](../planar-first-passage/limit-shape.md)

## Proof depends on

- [Kingman's subadditive ergodic theorem](../../../Dynamics/ergodic-theory/kingman-s-subadditive-ergodic-theorem/kingman-ae-general.md)
- [Exponential decay below $p_c$](../sharpness/sharpness-of-the-phase-transition-for-bernoulli/cross-prob-exp-decay-of-lt-pc.md)

## Sources

- J. T. Cox and R. Durrett, Some limit theorems for percolation processes with necessary and sufficient conditions, Annals of Probability 9 (1981), 583-603, <https://doi.org/10.1214/aop/1176994364>.
