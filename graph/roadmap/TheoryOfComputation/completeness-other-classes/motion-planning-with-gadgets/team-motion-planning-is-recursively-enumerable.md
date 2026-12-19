# Team motion planning with any set of gadgets is recursively enumerable

Whatever gadgets an instance uses, the team motion-planning instances on which the White team can force a win can be listed
by a machine.

**Lemma.** Consider team motion planning in the sense of [gadgets and motion-planning games](gadgets-and-motion-planning-games.md),
with instances consisting of finitely many gadgets, each given by its transition graph, their initial states, the connection
graph, the robots with their start and goal locations, the partition of the players into the White and Black teams and the
cyclic order of the players, each instance encoded as a natural number. The predicate on instances saying that the White team
has a forced win is [recognizable by a multi-stack
machine](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md). In particular, for any set of
gadgets, the same machine halts on an instance built from copies of gadgets in that set exactly when the White team has a
forced win in it.

## Depends on

- [Gadgets and motion-planning games](gadgets-and-motion-planning-games.md)
- [Recognizability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [König's lemma for finitely branching graphs](../../../ComputerScience/concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Sources

- E. D. Demaine, D. H. Hendrickson, J. Lynch, "Toward a general complexity theory of motion planning: characterizing which gadgets make games hard", in *11th Innovations in Theoretical Computer Science Conference (ITCS 2020)*, Leibniz International Proceedings in Informatics 151, Schloss Dagstuhl, 2020, article 62, doi:[10.4230/LIPIcs.ITCS.2020.62](https://doi.org/10.4230/LIPIcs.ITCS.2020.62), read in this LIPIcs version, whose numbering and page numbers are used here: §4, Lemma 14 and its proof, pp. 62:21–62:22.
