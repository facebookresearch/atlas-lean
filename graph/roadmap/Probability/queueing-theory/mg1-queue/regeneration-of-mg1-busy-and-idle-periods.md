# Regeneration of busy and idle periods in the M/G/1 queue

Consider a work-conserving, first-come first-served single-server queue with
[Poisson arrivals](../../point-processes/poisson-processes/is-poisson-process.md)
of rate $\lambda>0$. Successive customers have independent service times with
the law of a nonnegative random variable $B$, independent of the arrivals.
Assume $0<\mathbb E[B]<\infty$ and $\rho=\lambda\mathbb E[B]<1$.

Start with an empty queue. A cycle begins at an arrival that finds it empty.
Its busy period $D_j$ ends when the system is next empty, and its idle period
$I_j$ lasts until the next arrival. This node covers the claim that the pairs
$(D_j,I_j)$ are independent and identically distributed, that $I_j$ is
exponential of rate $\lambda$ and independent of $D_j$, that both durations
have finite mean, and that the beginning times of successive cycles therefore
form a renewal process if the first beginning time is taken as time zero. If
the first service ends instantly and there is no other customer, the busy
period has length zero.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Renewal processes](../../point-processes/renewal-processes/renewal-processes.md)

## Expansion

This page becomes ready once these prerequisites are stated:

- for the M/G/1 queue above, that the pairs $(D_j,I_j)$ of successive busy and idle periods are independent and identically distributed, with $I_j$ exponential of rate $\lambda$ and independent of $D_j$, and that $\mathbb E[D_j]$ is finite. Adan and Resing define the cycle and give the exponential idle period in §4.6 (p. 37), in the chapter on the M/M/1 queue, and say in §7.9 (p. 73) only that the M/G/1 mean busy period is determined "in exactly the same way". They do not state these independence, identical-distribution and finiteness clauses for the M/G/1 queue, so a source that does, with its locators, is still needed.

## Sources

- I. Adan and J. Resing, [*Queueing Systems*](https://www.win.tue.nl/~iadan/queueing.pdf), lecture notes, Eindhoven University of Technology: Chapter 7, p. 61, for the M/G/1 setting; §4.6, p. 37, for the cycle as a busy period followed by an idle period and for the exponential idle period of mean $1/\lambda$, stated for the M/M/1 queue; §7.9, p. 73, for the mean busy period of the M/G/1 queue.
