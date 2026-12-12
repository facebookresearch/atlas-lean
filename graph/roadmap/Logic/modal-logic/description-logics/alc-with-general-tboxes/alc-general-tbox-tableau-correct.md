# Correctness of the subset-blocking tableau for general ALC TBoxes

For an ALC concept $C_0$ and a finite general ALC TBox $T$, the [subset-blocking tableau](alc-general-tbox-subset-blocking-tableau.md) terminates, and has a complete clash-free branch if and only if $C_0$ is [satisfiable with respect to](../../alc-description-logic/concept-satisfiable.md) $T$.

**Proof idea.** Every label uses subconcepts of the two inputs in negation normal form. Labels only grow along a branch. A name can generate only finitely many successors, one per existential restriction lacking a witness. If infinitely many names generated successors, choose generating steps in time order with strictly increasing source names, which is possible since each name generates only finitely often and has only finitely many predecessors in the enumeration. Two of those steps would use the same label, so at the later step the earlier name's current label would still contain that label. That step would be blocked. With finitely many generators, all rules on one branch can make only finitely many additions. Finite branching of the search then gives termination.

A model of $C_0$ and $T$ guides the choices of disjuncts and provides witnesses for new names; adding the global assertion preserves this model. Conversely, for a complete clash-free ABox take its names as the domain and interpret each atomic concept by its positive assertions. At an unblocked name use its explicit role successors; at a blocked name use those of its least blocker. The least blocker is itself unblocked by transitivity of inclusion and of the name order. Induction on the label concepts gives the truth of every labelled concept. For a universal or existential restriction at a blocked name, the same restriction is in its blocker's label; completeness at the blocker supplies, respectively, the universal constraints on its successors or an existential witness among them. Every name is labelled with the global concept, and $x_0$ is labelled with $C_0$ in negation normal form.

## Depends on

- [Subset-blocking tableau for ALC with a general TBox](alc-general-tbox-subset-blocking-tableau.md)
- [Concept Satisfiable](../../alc-description-logic/concept-satisfiable.md)
- [Models TBox](../../alc-description-logic/models-tbox.md)

## Proof depends on

- [A single global concept for an ALC TBox](alc-tbox-single-global-concept.md)

## Sources

- F. Baader and U. Sattler, “An overview of tableau algorithms for description logics”, *Studia Logica* 69(1):5–40, 2001, <https://lat.inf.tu-dresden.de/research/papers/2001/BaaderSattler-StudiaLogica.pdf>, §3, Lemma 1 (p. 8), and §5.2, the soundness, completeness and termination of ordered subset blocking (p. 18 in the linked copy).
- F. Baader, M. Buchheit and B. Hollunder, “Cardinality Restrictions on Concepts”, *Artificial Intelligence* 88(1–2):195–213, 1996, <https://lat.inf.tu-dresden.de/research/papers/1996/BaaderBuchheit%2B-AIJ-1996.pdf>, §§4–5, Definition 4.3, Propositions 5.1–5.2, and Lemmas 5.3 and 5.5 (pp. 13–18 in the linked author copy), for the successor construction, label growth and finite-label termination argument. In the ALC rules there are no number restrictions, inequalities or name merges.
