# Càdlàg paths from left limits along rational times

Let $E$ be a compact metric space and $y:[0,\infty)\to E$ a right-continuous path. Suppose that for every $t>0$ its values at rational times strictly below $t$ converge to a limit $\ell_t$ as those times approach $t$. Then $y$ is càdlàg: its values at arbitrary real times strictly below $t$ also converge to $\ell_t$ as those times approach $t$.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md), for the càdlàg path convention on bounded intervals.

## Proof

Fix $t>0$ and let $s_n<t$ tend to $t$. By right continuity at $s_n$, choose a rational $q_n\in(s_n,t)$ with $d(y(q_n),y(s_n))<1/n$. Then $q_n$ tends to $t$ from below. The hypothesis gives $y(q_n)\to\ell_t$, so $y(s_n)\to\ell_t$ by the triangle inequality.

## Sources

- Rui Dong, [*Feller Processes and Semigroups*](https://www.stat.berkeley.edu/~pitman/s205s03/lecture27.pdf), Berkeley Stat 205B, Lecture 27 (Spring 2003), proof of Theorem 27.8, p. 6. The final path-regularity step uses right continuity and left limits along rationals to conclude that the paths are càdlàg; the proof above gives the rational approximation for that step.
