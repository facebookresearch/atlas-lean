# Team private constraint logic reduces to team motion planning with the locking 2-toggle

Each team private constraint logic game can be turned into a team motion-planning game on locking 2-toggles with three robots,
which the White team wins exactly when it wins the constraint-logic game.

**Theorem.** There is a computable map sending each instance of [team private constraint
logic](two-player-and-team-private-constraint-logic.md) to an instance of team motion planning, in the sense of [gadgets
and motion-planning games](gadgets-and-motion-planning-games.md), whose gadgets are copies of the locking 2-toggle and whose
players are one Black player $B$ and two White players $W_1, W_2$ moving in the order $B, W_1, W_2$, such that the White team
has a forced win in the constraint-logic instance exactly when it has one in its image. The image has a number of locking
2-toggles linear in the number of edges of the constraint graph. In particular team private constraint logic [many-one
reduces](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) to team motion
planning with the locking 2-toggle.

## Depends on

- [Two-player and team private constraint logic](two-player-and-team-private-constraint-logic.md)
- [Gadgets and motion-planning games](gadgets-and-motion-planning-games.md)
- [Mapping reductions are computed by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

None.

## Expansion

- Build the constraint graph from the vertex and edge gadgets of the one-player reduction from nondeterministic constraint
  logic, made of locking 2-toggles, with the 1-toggles of the two-player reduction added at each edge gadget (Demaine,
  Hendrickson and Lynch, 2020, §2.2, proof of Theorem 6 and Figures 6 and 7, pp. 62:9–62:11, and §3, proof of Theorem 12
  and Figure 21, pp. 62:18 and 62:20).
- Prove that these 1-toggles let a player at an edge gadget set the incident vertex gadgets and come back (stated without
  proof in Demaine, Hendrickson and Lynch, 2020, §3, proof of Theorem 12, p. 62:18, and Figure 21, p. 62:20).
- Add to each edge gadget two locking 2-toggles that $W_1$ or $W_2$ reaches from its visibility area when it may see that
  edge (Demaine, Hendrickson and Lynch, 2020, §4, proof of Theorem 15, p. 62:22, and Figure 25, p. 62:25).
- Prove that a White player at these two locking 2-toggles learns how the edge is oriented without being able to traverse
  either of them (stated without proof in Demaine, Hendrickson and Lynch, 2020, §4, Figure 25, p. 62:25).
- Give each player a region with an edge-selection area holding a locking 2-toggle for each edge the player may reverse,
  $k$ of them open at the start, a path to the constraint-logic area through delay lines of 1-toggles, each a single tunnel
  of a locking 2-toggle, a visibility area for each White player, and for $W_2$ a timer that ends at $S$
  (Demaine, Hendrickson and Lynch, 2020, §3, proof of Theorem 12, p. 62:18, and §4, proof of
  Theorem 15 and Figure 24, pp. 62:22–62:24).
- Enforce the order $B, W_1, W_2$ with the locking 2-toggles $L_1, L_2, P, Q, R, S, V, X, Y, Z$ of Figure 24, delay lines of
  lengths $b = 2k + 3$, $c = 8k + 7$ and $d = k + 3$ and a timer of length $t = 31k + 27$, which satisfy
  $t > 2(b + c + 2) + 2 + 11k$, $4c > t$, $b > 2k + 2$ and $2d > 2k + 4$ (Demaine, Hendrickson and Lynch, 2020, §4, proof of
  Theorem 15, pp. 62:22–62:23, and Figure 24, p. 62:24).
- Prove that under these constraints no player and no team gains by deviating from normal play, in which the players take
  turns of the constraint-logic game in the order $B, W_1, W_2$ (stated without proof in Demaine, Hendrickson and Lynch,
  2020, §4, proof of Theorem 15, pp. 62:22–62:23).

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62), read in this LIPIcs version, whose numbering and page numbers are used here: §4, proof of Theorem 15 and Figures 24 and 25, pp. 62:22–62:25, with the constructions it reuses from §2.2 and §3, pp. 62:9–62:11 and 62:17–62:20.
