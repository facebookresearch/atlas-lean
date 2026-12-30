# Memory satisfiability reduces to global sabotage satisfiability

Let $\varphi$ be a formula of the [monomodal memory logic](monomodal-memory-logic.md) $\mathcal{ML}(\mathsf r,\mathsf k)$, let $s$ be a propositional letter that does not occur in $\varphi$, and let $\tau(\varphi)$ be its [translation into global sabotage logic](global-sabotage-translation.md). Then $\varphi$ is satisfiable, at some world of some Kripke model with initially empty memory, if and only if $\tau(\varphi)$ is satisfiable in [$\mathcal{ML}(\langle gsb\rangle)$](relation-changing-modal-logics.md).

No normal form is assumed for $\varphi$.

## Depends on

- [Monomodal memory logic](monomodal-memory-logic.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Translation of memory logic into global sabotage logic](global-sabotage-translation.md)

## Proof depends on

- [Global sabotage expresses that a world has exactly one successor with a given letter](unique-successor-by-global-sabotage.md)
- [Modal depth of a memory-logic formula](memory-logic-modal-depth.md)
- [Delete rel](delete-rel.md)
- [Update valuation](update-valuation.md)

## Expansion

A good expansion proves by induction on subformulas that, after the deletion of some edges to $s$-worlds, the translation of a subformula holds at a world exactly if the subformula holds there with the memory formed by the worlds that have lost their edge.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>. Numbering and pages of the version read, the 2018 copy on an author's website, not the version of record: §4.2.1, “Global Sabotage,” p. 18, Definition 26 and Propositions 27 and 28, p. 19, and Lemma 29 with its proof, pp. 19–20, for the corresponding statement about formulas in proper normal form. The statement is derived here.
