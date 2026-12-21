# Expected payoff as a discounted path series

Fix a finite state set $S$, initial state $s$, real transition matrix $P$, and real functions
$d,r$ on $S$. For every length $k\ge 0$, sum over all sequences of $k$ successors from $s$.
A sequence contributes its transition probability product times the continuation factors at
its first $k$ states and the amount $(1-d(j))r(j)$ at its last state $j$. Sum these stage
contributions over $k$. This defines the expected payoff for stochastic $P$ and $0\le d<1$;
outside these assumptions the total is defined to be zero for a nonsummable family.

## Sources

- Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1), 8 June 2010, §3, (5), and §4, (9)–(10) in Lemma 4; *EPTCS* 25 (2010), 7–21. This is the finite-path expectation formulation.
