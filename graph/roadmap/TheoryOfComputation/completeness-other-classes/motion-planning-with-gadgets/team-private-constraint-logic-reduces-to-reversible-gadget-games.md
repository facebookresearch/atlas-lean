# Team private constraint logic reduces to team motion planning with any interacting-tunnel reversible deterministic gadget

Team private constraint logic reduces to team motion planning with copies of any fixed reversible deterministic gadget with
interacting tunnels, with the same three players as for the locking 2-toggle.

**Theorem.** Let $G$ be a $k$-tunnel gadget, in the sense of [gadgets and motion-planning
games](gadgets-and-motion-planning-games.md), that is reversible, deterministic and has interacting tunnels. There is a
computable map sending each instance of [team private constraint logic](two-player-and-team-private-constraint-logic.md) to
an instance of team motion planning whose gadgets are copies of $G$, with one Black player $B$ and two White players
$W_1, W_2$ moving in the order $B, W_1, W_2$, such that the White team has a forced win in the constraint-logic instance
exactly when it has one in its image. In particular team private constraint logic [many-one
reduces](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to team motion
planning with $G$.

## Depends on

- [Two-player and team private constraint logic](two-player-and-team-private-constraint-logic.md)
- [Gadgets and motion-planning games](gadgets-and-motion-planning-games.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Team private constraint logic reduces to team motion planning with the locking 2-toggle](team-private-constraint-logic-reduces-to-locking-2-toggle-games.md)
- [Every interacting-tunnel reversible deterministic gadget simulates the locking 2-toggle](reversible-deterministic-gadgets-simulate-the-locking-2-toggle.md)

## Expansion

- Replace each locking 2-toggle of [the reduction for the locking
  2-toggle](team-private-constraint-logic-reduces-to-locking-2-toggle-games.md) that only one player can reach by [its
  simulation by copies of $G$](reversible-deterministic-gadgets-simulate-the-locking-2-toggle.md), each of whose lines takes
  exactly six traversals of copies of $G$ to traverse (stated without proof in Demaine, Hendrickson and Lynch, 2020, §4, proof of
  Theorem 16, pp. 62:23–62:24).
- Simulate the shared locking 2-toggles $L_1$ and $L_2$ as the central locking 2-toggle of the two-player reduction is
  simulated, the player entitled to enter first leading any rival for it by six or more turns (stated without proof
  in Demaine, Hendrickson and Lynch, 2020, §4, proof of Theorem 16, p. 62:24).
- Replace each of $P, Q, R, S, X, Y$ and $Z$ by one copy of $G$ in the state $1$ of the first step of [the simulation
  page](reversible-deterministic-gadgets-simulate-the-locking-2-toggle.md), together with five more gadgets that only add
  delay, its second tunnel leading to a win gadget (Demaine, Hendrickson and Lynch, 2020, §4, proof of Theorem 16, p. 62:24).
- Prove that each of the copies at $S, Q, R, Y$ and $Z$ is in state $1$ or $2$ as long as the game is going, and that the copy at $P$ or $X$ leaves these states only when Black is about to win (stated without proof in Demaine, Hendrickson and Lynch, 2020, §4, proof of Theorem 16, p. 62:24).
- Implement $V$ and the visibility locking 2-toggles of the edge gadgets by the three-path construction of Figure 26, in
  which $B$ always has two paths and a White player sees the orientation but cannot affect it (stated without proof in
  Demaine, Hendrickson and Lynch, 2020, §4, proof of Theorem 16, p. 62:24, and Figure 26, p. 62:26).

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62), read in this LIPIcs version, whose numbering and page numbers are used here: §4, proof of Theorem 16 and Figure 26, pp. 62:23–62:26, with §3, proof of Theorem 13, pp. 62:19–62:20.
