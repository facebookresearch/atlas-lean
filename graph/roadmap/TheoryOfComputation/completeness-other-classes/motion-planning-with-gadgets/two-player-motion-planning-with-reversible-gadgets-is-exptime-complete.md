# Two-player motion planning with reversible deterministic gadgets is EXPTIME-complete

Deciding whether the first of two players with complete information can force a win is EXPTIME-complete for motion planning
with the locking 2-toggle, and for any fixed reversible deterministic gadget with interacting tunnels.

**Theorem.** In the sense of [gadgets and motion-planning games](gadgets-and-motion-planning-games.md):

1. two-player motion planning with copies of the locking 2-toggle is
   [EXPTIME-complete](../../complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md);
2. for every $k$-tunnel gadget $G$ that is reversible, deterministic and has interacting tunnels, two-player motion planning
   with copies of $G$ is EXPTIME-complete.

## Depends on

- [Gadgets and motion-planning games](gadgets-and-motion-planning-games.md)
- [EXPTIME-completeness](../../complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)

## Proof depends on

- [Two-player and team private constraint logic](two-player-and-team-private-constraint-logic.md)
- [Every interacting-tunnel reversible deterministic gadget simulates the locking 2-toggle](reversible-deterministic-gadgets-simulate-the-locking-2-toggle.md)
- [Polynomial-time many-one reducibility](../../complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Expansion

- Prove that two-player motion planning with any set of gadgets is decided by an alternating Turing machine in polynomial
  space, which keeps the current configuration, the states of all gadgets and the positions of both robots, and guesses the
  first player's moves existentially and the second player's universally (Demaine, Hendrickson and Lynch, 2020, §3, Lemma 11
  and its proof, p. 62:17).
- Alternating polynomial space equals deterministic exponential time (stated without proof in Demaine, Hendrickson and Lynch,
  2020, §3, proof of Lemma 11, p. 62:17).
- [Two-player constraint logic](two-player-and-team-private-constraint-logic.md) is EXPTIME-hard (used without proof in
  Demaine, Hendrickson and Lynch, 2020, §3, proof of Theorem 12, p. 62:19, and Appendix A.1, p. 62:40, citing Demaine and
  Hearn, 2008, and Hearn and Demaine, 2009).
- Build from a two-player constraint logic instance on a constraint graph with $n$ edges a system of $O(n)$ locking
  2-toggles, with the constraint-logic gadgets of the one-player reduction modified as in Figure 21, one locking 2-toggle in
  front of the constraint-logic area, and for each player an edge-selection area and a timer, of length $n + 6$ for Black and
  $2n + 12$ for White (Demaine, Hendrickson and Lynch, 2020, §2.2, proof of Theorem 6, pp. 62:10–62:11, and §3, proof of
  Theorem 12 and Figures 20 and 21, pp. 62:17–62:20).
- Prove that White has a forced win in that system exactly when it has one in the constraint-logic instance, so that
  two-player constraint logic [reduces in polynomial
  time](../../complexity-classes/polynomial-time-on-single-tape-machines/polytime-many-one.md) to two-player motion planning
  with the locking 2-toggle (stated without proof in Demaine, Hendrickson and Lynch, 2020, §3, proof of Theorem 12,
  pp. 62:18–62:19).
- Prove that replacing each locking 2-toggle of that reduction by [its simulation by copies of
  $G$](reversible-deterministic-gadgets-simulate-the-locking-2-toggle.md), and delaying Black's start by six turns, gives a
  reduction for $G$ (stated without proof in Demaine, Hendrickson and Lynch, 2020, §3, proof of Theorem 13, pp. 62:19–62:20).

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62), read in this LIPIcs version, whose numbering and page numbers are used here: §3, Lemma 11 and Theorems 12 and 13 with their proofs, pp. 62:17–62:20.
