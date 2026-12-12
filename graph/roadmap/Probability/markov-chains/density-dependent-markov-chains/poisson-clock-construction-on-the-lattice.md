# Poisson clock construction of bounded lattice jump paths

Fix an integer $d\ge 1$, a scale $N\ge 1$, and a finite set $\Lambda\subseteq\mathbb Z^d\setminus\{0\}$. For each $l\in\Lambda$ let $\beta_l:\mathbb R^d\to[0,\infty)$ be bounded and continuous. Let $(Y_l)_{l\in\Lambda}$ be independent unit-rate Poisson counting processes starting at zero, and let $X^N_0$ be a random point of $N^{-1}\mathbb Z^d$ independent of those processes.

On an event of probability one there is a unique càdlàg path in $N^{-1}\mathbb Z^d$ satisfying, simultaneously for all $t\ge 0$,

$$X^N_t=X^N_0+\sum_{l\in\Lambda}\frac{l}{N}Y_l\!\left(N\int_0^t\beta_l(X^N_s)\,ds\right).$$

The solution is a measurable process. It has only finitely many jumps in every bounded time interval. In the one-direction case $d=1$, $\Lambda=\{1\}$ and $\beta_1\equiv\lambda>0$, the solution is $X^N_0+Y_1(N\lambda t)/N$.

## Depends on

- [Exponential interarrivals give a Poisson process](../../point-processes/poisson-processes/is-poisson-process-count.md)

## Expansion

Write $A_l(t)=N\int_0^t\beta_l(X^N_s)\,ds$. While the state is $x$, clock $l$ advances at speed $N\beta_l(x)$. For a positive speed, the candidate waiting time is the distance from the current internal time to the next Poisson point, divided by that speed. A clock of speed zero takes no part in the minimum. If every speed is zero, continue the path at $x$ forever.

For well-definedness, use induction over the jump times and channel labels already observed, not conditioning on the full driving paths. Initially the first gaps are independent exponential variables. At a jump, the winning channel advances to its next gap. Each losing positive-speed channel has revealed only that its gap exceeded the amount advanced, so exponential memorylessness gives an independent fresh residual in its own clock time; an inactive clock reveals nothing. This inductive conditional law rules out simultaneous finite minima almost surely, at every finite step.

On $[0,T]$, clock $l$ cannot advance past $N T\sup\beta_l$. Each step uses a previously unused point of one clock. The sum of the Poisson counts up to these deterministic bounds is finite almost surely, so the recursion cannot accumulate in finite time. Measurability follows by induction from the next-point and minimum operations. The integral equation forces each successive jump time and direction by the same minimum rule, giving uniqueness for the prescribed drivers.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658), Wiley (1986), Chapter 6, §4, equations (4.2)–(4.5) and Theorem 4.1(a)–(c), pp. 326–328, for the pathwise lattice time change and its identification. Here the lattice is rescaled by $1/N$ and only finitely many directions have nonzero, uniformly bounded rates. Chapter 4, §2, equations (2.1)–(2.3), pp. 162–163, give the bounded-rate jump-process construction for all times from an arbitrary initial law.
