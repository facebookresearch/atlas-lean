# The rational time constant extends continuously to the plane

Give each unoriented nearest-neighbor edge $e$ of $\mathbb Z^2$ a passage time $\tau_e\ge0$, the family $(\tau_e)$ independent and identically distributed with law $F$, and let $T(x,y)$ be the infimum of the sums of the passage times along finite lattice paths from $x$ to $y$. Assume $\mathbb E\min\{t_1,t_2,t_3,t_4\}<\infty$ for independent copies $t_i$ of $\tau_e$, and that for each $x\in\mathbb Q^2$ the limit $\mu(x)=\lim_{n\to\infty}T(0,nx)/n$ exists almost surely, with $nx$ read through the coordinatewise floor. Then for $x,y\in\mathbb Q^2$ and $c\in\mathbb Q$

1. $\mu(x+y)\le\mu(x)+\mu(y)$;
2. $\mu(cx)=|c|\,\mu(x)$;
3. $\mu(Ax)=\mu(x)$ for each of the eight signed $2\times2$ permutation matrices $A$, the linear maps that send $\mathbb Z^2$ and its edges onto themselves;
4. $|\mu(x)-\mu(y)|\le\mu(e_1)\,\lVert x-y\rVert_1$, where $e_1=(1,0)$ and $\lVert z\rVert_1=|z_1|+|z_2|$;
5. exactly one continuous function on $\mathbb R^2$ agrees with $\mu$ on $\mathbb Q^2$.

## Depends on

- [Passage Time](../passage-time.md)
- [Iid Edge Law](../iid-edge-law.md)
- [Lattice Floor](../lattice-floor.md)

## Proof depends on

None.

## Sources

- A. Auffinger, M. Damron and J. Hanson, *50 Years of First-Passage Percolation*, AMS University Lecture Series 68 (2017), authors’ copy dated 8 November 2015, §2.1, (2.4) and properties 1–4, p. 11.
