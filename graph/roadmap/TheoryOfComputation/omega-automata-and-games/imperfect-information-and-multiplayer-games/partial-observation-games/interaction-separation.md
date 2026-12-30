# Interaction separation in games of partial observation

A [partial-observation stochastic game](partial-observation-stochastic-games-and-qualita.md) $G = \langle S, A_1, A_2, \delta, \mathcal{O}_1, \mathcal{O}_2 \rangle$ satisfies *interaction separation* if $S$ is the disjoint union of a set $S_A$ of *action states* and a set $S_P$ of *probabilistic states* such that

1. for every $s \in S_A$ and all actions $a_1 \in A_1$ and $a_2 \in A_2$, the distribution $\delta(s, a_1, a_2)$ gives probability $1$ to one state of $S_P$;
2. for every $s \in S_P$, the distribution $\delta(s, a_1, a_2)$ gives probability $1$ to $S_A$ and does not depend on $a_1$ and $a_2$; it is written $\delta(s, -, -)$.

Thus the players' actions matter only at the action states, and the moves out of the probabilistic states are random and ignore the actions.

## Depends on

- [Partial-observation stochastic games](partial-observation-stochastic-games-and-qualita.md)

## Proof depends on

None.

## Sources

- K. Chatterjee, L. Doyen, H. Gimbert and T. A. Henzinger, *Randomness for free*, Information and Computation 245:3–16, 2015, doi:10.1016/j.ic.2015.06.003 (not read; unverified); read in arXiv:1006.0673v3, <https://arxiv.org/abs/1006.0673v3>, whose page numbers are used: §3.1, the interaction separation condition (p. 10) and Figure 4 (p. 11).
