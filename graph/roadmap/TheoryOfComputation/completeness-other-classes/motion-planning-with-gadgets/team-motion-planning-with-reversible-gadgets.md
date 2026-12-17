# Team motion planning with reversible deterministic gadgets is RE-complete

Deciding whether the White team has a forced win in a team motion-planning game, with unboundedly many moves and imperfect
information, is RE-complete already with copies of the locking 2-toggle, and with copies of any interacting-tunnel
reversible deterministic gadget.

**Theorem.** In the sense of [gadgets and motion-planning games](gadgets-and-motion-planning-games.md):

1. team motion planning with the locking 2-toggle gadget is RE-complete, and thus undecidable;
2. for every fixed interacting-$k$-tunnel reversible deterministic gadget, team motion planning with that gadget is
   RE-complete.

The input is a system of copies of the fixed gadget with initial states, the connection graph, the robots with their start
and goal locations, the partition into the White and Black teams and the cyclic order of the players. Hardness already holds
with one Black player B and two White players W1, W2 moving in the order B, W1, W2 (proof of Theorem 15 of the source). Membership
in RE holds for team motion planning with any set of gadgets. With perfect information and two players the problem with the
same gadgets is EXPTIME-complete instead.

## Depends on

- [Gadgets and motion-planning games](gadgets-and-motion-planning-games.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [Team motion planning with any set of gadgets is recursively enumerable](team-motion-planning-is-recursively-enumerable.md)
- [Team private constraint logic reduces to team motion planning with the locking 2-toggle](team-private-constraint-logic-reduces-to-locking-2-toggle-games.md)
- [Team private constraint logic reduces to team motion planning with any interacting-tunnel reversible deterministic gadget](team-private-constraint-logic-reduces-to-reversible-gadget-games.md)
- [Two-player and team private constraint logic](two-player-and-team-private-constraint-logic.md)
- [The halting problem is recognizable by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Two-player motion planning with reversible deterministic gadgets is EXPTIME-complete](two-player-motion-planning-with-reversible-gadgets-is-exptime-complete.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Expansion

- Prove that every recursively enumerable predicate many-one reduces to [team private constraint
  logic](two-player-and-team-private-constraint-logic.md) (stated without proof in Demaine, Hendrickson and Lynch, 2020, §4,
  p. 62:22, and Appendix A.1, p. 62:41).
- Prove that the predicates recognizable by a multi-stack machine are exactly the recursively enumerable predicates
  ([Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)).
- Prove that a predicate to which every predicate recognizable by a multi-stack machine many-one reduces is not decidable
  by a multi-stack machine, since the halting problem is
  [recognizable](../../computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md) but
  [not decidable](../../computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md) by such machines, and
  [decidability transfers along mapping reductions](../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
  (used without proof in Demaine, Hendrickson and Lynch, 2020, §4, Theorem 15, p. 62:22).

## Remarks

- Team Private Constraint Logic, whose undecidability the source recalls from Hearn and Demaine and from which it derives RE-completeness, ultimately by reduction from acceptance of a Turing machine on the empty input.

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62). Numbering of the version read, arXiv:1812.03592v2 (titled "Toward a General Theory of Motion Planning Complexity: Characterizing Which Gadgets Make Games Hard"): Section 4: Theorem 15 (the locking 2-toggle), Theorem 16 (arbitrary interacting-tunnel reversible deterministic gadgets), Lemma 14 (membership in RE) and the discussion of Team Private Constraint Logic before Theorem 15; Theorems 12 and 13 (the two-player case).
- E. D. Demaine, D. H. Hendrickson, J. Lynch, the same article, read in its LIPIcs version, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62): its Lemma 14 and Theorems 12, 13, 15 and 16 are the results cited above under those numbers, and the page locators of the Expansion's steps are this version's (§4, Theorem 15, p. 62:22; Appendix A.1, p. 62:41).
