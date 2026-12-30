# Recursive Büchi games and their winner problem

A *recursive Büchi game* is a tuple $G=(V,E,\mathrm{Own},\mathrm{Fin},v_I)$. Here $V$ is a decidable set of finite binary strings, $E\subseteq V\times V$ is a decidable directed edge relation, $\mathrm{Own}$ and $\mathrm{Fin}$ are decidable subsets of $V$, and $v_I\in V$. There is no finiteness requirement on $V$ or on a vertex's set of successors.

Play starts at $v_I$. At a vertex in $\mathrm{Own}$, player 0 selects a successor along $E$; at any other vertex, player 1 selects a successor. If no successor exists, the player whose turn it is loses. An infinite play $v_0,v_1,\ldots$ is won by player 0 exactly when for every $n\in\mathbb N$ there is an $m\ge n$ with $v_m\in\mathrm{Fin}$; otherwise player 1 wins.

A strategy for a player selects a legal successor after each finite legal history from $v_I$ at which that player owns the last vertex and has a legal move. A strategy is winning if every maximal play consistent with it is won by that player. Neither the strategy nor the plays quantified over are required to be computable.

Using a fixed effective coding of finite strings, pairs, and Turing machines by natural numbers, a game code specifies $v_I$ and machines deciding membership in $V$, $E$, $\mathrm{Own}$, and $\mathrm{Fin}$. The machines must halt on every input of the appropriate type, and their accepted sets and the designated start must satisfy the tuple conditions above. The winner problem on these valid codes asks whether player 0 has a winning strategy; it imposes no answer on invalid codes.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [Multi-Buffer Simulations for Trace Language Inclusion](https://arxiv.org/html/1609.04098v1), GandALF 2016, *Electronic Proceedings in Theoretical Computer Science* 226, §4, definition of a recursive Büchi game and its decision problem immediately before the complexity discussion.
