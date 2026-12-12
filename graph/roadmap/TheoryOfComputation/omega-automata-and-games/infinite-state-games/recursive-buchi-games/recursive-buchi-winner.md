# The recursive Büchi winner problem

A recursive Büchi game consists of a decidable set $V$ of vertices, a decidable edge relation $E\subseteq V\times V$, decidable sets $O,F\subseteq V$, and an initial vertex $v_I\in V$. Play starts at $v_I$. At a vertex in $O$, player 0 chooses a successor along $E$; at any other vertex, player 1 chooses. A player who has no legal move loses. On an infinite play $v_0,v_1,\ldots$, player 0 wins exactly when $v_i\in F$ for infinitely many $i$.

The input is $v_I$ and Turing machines deciding $V,E,O,F$ on vertex codes or pairs of codes (finite binary strings may be used). The machines are promised to halt and to describe a game as above. The question is whether player 0 has a strategy that wins every maximal play from $v_I$ consistent with it. A strategy chooses a legal successor after each history where the player has a move; it need not be computable.

## Depends on

- [Decidability by Turing machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- M. Hutagalung, N. Hundeshagen, D. Kuske, M. Lange and É. Lozes, [“Multi-Buffer Simulations for Trace Language Inclusion”](https://doi.org/10.4204/EPTCS.226.15), *EPTCS* **226** (2016), §4, p. 218, definition of a recursive Büchi game and its winner problem; p. 219 for the binary encoding of vertices.
