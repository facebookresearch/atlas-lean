# Poisson clock construction of bounded lattice jump paths

Fix an integer $d\ge 1$, a scale $N\ge 1$, and a finite set $\Lambda\subseteq\mathbb Z^d\setminus\{0\}$. For each $l\in\Lambda$ let $\beta_l:\mathbb R^d\to[0,\infty)$ be bounded and continuous. Let $(Y_l)_{l\in\Lambda}$ be independent [Poisson processes](../../point-processes/poisson-processes/is-poisson-process.md) of rate $1$ whose paths are almost surely right-continuous, such as the [counting processes](../../point-processes/poisson-processes/count.md) of independent sequences of independent exponential interarrival times of rate $1$, and let $X^N_0$ be a random point of $N^{-1}\mathbb Z^d$ independent of those processes.

On an event of probability one there is a unique càdlàg path in $N^{-1}\mathbb Z^d$ satisfying, simultaneously for all $t\ge 0$,

$$X^N_t=X^N_0+\sum_{l\in\Lambda}\frac{l}{N}Y_l\!\left(N\int_0^t\beta_l(X^N_s)\,ds\right).$$

The solution is a measurable process. It has only finitely many jumps in every bounded time interval. In the one-direction case $d=1$, $\Lambda=\{1\}$ and $\beta_1\equiv\lambda>0$, the solution is $X^N_0+Y_1(N\lambda t)/N$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md): its paths have values in $\mathbb N$ and are almost surely nondecreasing with value $0$ at time $0$, but need not be right-continuous.
- [Counting process of interarrival times](../../point-processes/poisson-processes/count.md), for the example of the clocks

## Proof depends on

- [Exponential interarrivals give a Poisson process](../../point-processes/poisson-processes/is-poisson-process-count.md), for the example of the clocks
- [Counting process has nondecreasing paths almost surely](../../point-processes/poisson-processes/ae-count-monotone.md), with arrival times that tend to infinity, for the right-continuity in this example

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658), Wiley (1986), Chapter 6, §4, equations (4.2)–(4.5) and Theorem 4.1(a)–(c), pp. 326–328, for the pathwise lattice time change and its identification. Here the lattice is rescaled by $1/N$ and only finitely many directions have nonzero, uniformly bounded rates. Chapter 4, §2, equations (2.1)–(2.3), pp. 162–163, give the bounded-rate jump-process construction for all times from an arbitrary initial law.
