# Transition law under two fixed stationary strategies

In a turn-based game with state type $S$, let $A(s)$ be the actions at $s$, let a Boolean flag
select Max or Min at each state, and assign to every state-action pair a finitely supported
real probability distribution on successors. Each player specifies a deterministic action for
each state, independent of time and past play. At $s$ the transition row is the distribution
of the action specified by its owner (true selects Max). The other player's choice there is
ignored. This definition by itself does not need finite state or action types.

## Sources

- Gimbert and Zielonka, [arXiv:1006.1402v1](https://arxiv.org/pdf/1006.1402v1), 8 June 2010, §4, proof of Lemma 4 before (7); *EPTCS* 25 (2010), 7–21.
