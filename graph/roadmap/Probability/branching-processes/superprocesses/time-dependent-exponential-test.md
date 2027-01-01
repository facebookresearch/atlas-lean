# Time-dependent exponential test for finite-type branching

Let $A$ be a [rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md) on a nonempty finite set $E$, let $c>0$, and write $F_h(x)=e^{-\langle h,x\rangle}$, where $\langle h,x\rangle=\sum_i h_ix_i$. Let $X$ be a continuous $[0,\infty)^E$-valued process adapted to a filtration $(\mathcal F_s)$, started at a deterministic point. Assume that for each fixed $h\in(0,\infty)^E$ the process

$$
F_h(X_s)-F_h(X_0)-\int_0^sF_h(X_r)\langle ch^2-Ah,X_r\rangle\,dr
$$

is an $(\mathcal F_s)$-martingale, with squares taken coordinatewise. Let $T>0$ and let $h:[0,T]\to(0,\infty)^E$ be continuously differentiable. Then

$$
F_{h_s}(X_s)-F_{h_0}(X_0)-\int_0^sF_{h_r}(X_r)\langle ch_r^2-Ah_r-\dot h_r,X_r\rangle\,dr,\qquad 0\le s\le T,
$$

is a bounded $(\mathcal F_s)$-martingale.

## Depends on

- [Rate matrix](../../markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [The exponential Laplace test](laplace-test.md)
- [The martingale problem](../../markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Expansion

A full proof page must establish, for $s<t$ and $B\in\mathcal F_s$:

- The bound $F_h(x)\,|\langle v,x\rangle|\le\max_i|v_i|/(e\delta)$ for $x\in[0,\infty)^E$ when every coordinate of $h$ is at least $\delta>0$, which makes all the integrands uniformly bounded on $[0,T]$.
- For a partition of $[s,t]$, the split of the increment of $F_{h_r}(X_r)$ over each interval into the change of $h$ at the right endpoint and the change of $X$ with $h$ frozen at the left endpoint, whose expectation on $B$ is given by the fixed-$h$ martingale.
- The limit as the mesh tends to $0$, by continuity of $X$, $h$ and $\dot h$ and dominated convergence.

## Sources

- The statement is derived here. The passage from fixed test functions to time-dependent ones is the subject of S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, ch. 4, Lemma 3.4 (not read; unverified).
- E. Perkins, [*Dawson–Watanabe Superprocesses and Measure-valued Diffusions*](https://personal.math.ubc.ca/~perkins/stflour.pdf), §II.5, Proposition II.5.7 and the display before (II.5.5), which use time-dependent test functions for a martingale problem posed on linear test functions rather than on exponentials.
