# The ω bipartite colouring problem reduces to synthesis for six-player Petri games

From a colouring constraint one can compute a six-player Petri game with a global safety condition and at most three system players at any time that has a winning strategy for the system players exactly when the constraint has a solution.

Let $C$ be a finite set of colours. An *$\omega$ bipartite colouring* is a map $f \colon \mathbb N \times \mathbb N \to C$, with initial colour $f(1, 1)$. Its diagonal, horizontal and vertical patterns are the pairs $(f(x, y), f(x+1, y+1))$, $(f(x, y), f(x+1, y))$ and $(f(x, y), f(x, y+1))$. A *colouring constraint* $(C_i, DP, VP, HP)$ consists of a set $C_i$ of initial colours and sets $DP$, $VP$, $HP$ of forbidden diagonal, vertical and horizontal patterns; $f$ satisfies it if $f(1, 1) \in C_i$ and no pattern of $f$ is forbidden. The *$\omega$ bipartite colouring problem* asks, given $C$ and a colouring constraint, whether some $\omega$ bipartite colouring satisfies it. Petri games, their unfoldings and winning strategies for the system players are as in Section 2 of the source; a $K$-player Petri game has $K$ tokens (Section 3).

**Theorem (Hannibal).** For every colouring constraint $CP$ one can compute a $6$-player Petri game $G_{CP}$ with a global safety condition, with at most three system players at any time, such that the system players have a winning strategy in $G_{CP}$ if and only if some $\omega$ bipartite colouring satisfies $CP$.

## Depends on

- [Place/transition Petri nets](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/place-transition-petri-nets.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Proof sketch

The game has a top part and a bottom part with three players each; the numbers of rounds played in the two parts give the coordinates $(x, y)$ of a cell. After an environment player chooses a check transition, a system player chooses a colour, and bad markings forbid inconsistent choices for the same cell, a non-initial colour at $(1, 1)$, and forbidden diagonal, vertical and horizontal patterns between players in the same round or one round apart. A solution $f$ gives the winning strategy choosing $f(x, y)$, since each system player knows the round counts from its causal history; conversely a winning strategy defines a colouring that satisfies the constraint (Definition 4.2 and Theorem 4.1 of the source).

## Sources

- P. Hannibal, "(Un)Decidability Bounds of the Synthesis Problem for Petri Games", in *Proceedings of the 14th International Symposium on Games, Automata, Logics, and Formal Verification (GandALF 2023)*, Electronic Proceedings in Theoretical Computer Science 390, 2023, pp. 115–131, doi:10.4204/EPTCS.390.8; read as arXiv:2310.01000v1, <https://arxiv.org/abs/2310.01000v1>: Section 4, Definitions 4.1 and 4.2, Theorem 4.1 with its proof and the remarks after it, and the definitions of Sections 2 and 3.
