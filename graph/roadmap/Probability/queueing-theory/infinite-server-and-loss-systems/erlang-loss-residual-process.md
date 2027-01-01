# Residual service process of the Erlang loss system

Fix an integer $c\ge 1$, an arrival rate $\lambda>0$ and a service time $B\ge 0$ of finite mean. The state $X(t)$ of the M/G/$c$/$c$ system records one remaining service time per busy server, without server labels. Its state space is

$$
S=\bigsqcup_{n=0}^c S_n,\qquad S_n=(0,\infty)^n/\mathfrak S_n,
$$

where $\mathfrak S_n$ permutes the coordinates. Thus a state is a multiset, with repeated values counted separately; $S_0$ consists of the empty multiset. A set is measurable if its inverse image in each ordered tuple space is Borel.

Arrivals form a Poisson process of rate $\lambda$. Mark the arrivals in order with independent copies of $B$. The arrival process, the sequence of marks and the initial state are mutually independent. The transition rule is as follows:

- Each entry decreases at unit speed. Delete it as soon as it reaches zero. Process any coincident completions before an arrival.
- An arrival finding $c$ entries is lost, regardless of its mark. Otherwise it starts service immediately: insert its mark if positive, and record no entry for a service of length zero.

The state at an event time is the state after the event. The number of busy servers is the size of the multiset. For $t\ge 0$ and measurable $A\subseteq S$, define the Markov transition probability $P_t(x,A)$ by starting at $x\in S$ and running these rules with fresh input for time $t$; it is the probability that the resulting multiset belongs to $A$.

## Depends on

- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Hitting time of a counting process](../../point-processes/poisson-processes/hitting-time.md): the successive arrival epochs.

## Proof depends on

None.

## Sources

- S. Zachary, [*A note on insensitivity in stochastic networks*](https://arxiv.org/pdf/math/0611526v1), §2, pp. 2–3 (single-class dynamics, the Erlang loss case and the unordered Markov state), p. 4 (zero workloads and transition kernels). The [arXiv listing](https://arxiv.org/abs/math/0611526v1) of 17 November 2006, read 21 December 2026, records acceptance for *Journal of Applied Probability* 44(1), March 2007.
- I. Adan and J. Resing, [*Queueing Systems*](https://iadan.win.tue.nl/queueing.pdf), Eindhoven University of Technology, 26 March 2015, §11.2, p. 115 (admission and loss).
