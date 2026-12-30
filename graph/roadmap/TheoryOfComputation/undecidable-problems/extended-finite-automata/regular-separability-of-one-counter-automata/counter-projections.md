# The two one-counter projections

Fix a [total deterministic two-counter decider](total-two-counter-deciders.md) $M$ with states $Q$ and an input $k\in\mathbb N$. Let $\Sigma$ consist of the instructions of $M$, each including its source state. A conditional instruction is **one** letter, not a separate letter for each branch.

For $i\in\{1,2\}$ the projection $A_i$ is a [one-counter automaton](one-counter-automata-and-one-counter-nets.md) over $\Sigma$ with control $Q$ tracking counter $i$. The initial configurations of $A_1,A_2$ are $(q_0,k)$ and $(q_0,0)$ respectively. Both require the exact final configuration $(q_{\mathrm{acc}},0)$, where $q_0$ and $q_{\mathrm{acc}}$ are the start and accepting states of $M$.

Each instruction $t$ contributes the following steps from its source, all reading $t$:

- An increment with target $r$ goes to $r$ with update $+1$ if it concerns counter $i$, and update $0$ otherwise.
- For a conditional decrement of counter $i$ with positive target $r$ and zero target $s$, use update $-1$ to $r$ and a zero test to $s$.
- For a conditional decrement of the other counter with the same target notation, use update $0$ to $r$ and update $0$ to $s$. Neither step tests the counter.

There are no other steps, in particular no silent moves.

## Depends on

- [Total deterministic two-counter deciders](total-two-counter-deciders.md)
- [One-counter automata and one-counter nets](one-counter-automata-and-one-counter-nets.md)

## Proof depends on

None.

## Sources

- W. Czerwiński and S. Lasota, [*Regular separability of one counter automata*](https://arxiv.org/pdf/1701.02808v5), *Logical Methods in Computer Science* 15(2):20 (2019), §2, p. 20:4 (automata), and §7, proof of Proposition 31, pp. 20:23–20:24 (the two transition tables).
