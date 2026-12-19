# Finite model property of intuitionistic propositional logic

If a formula $\varphi$ is not derivable from the empty context in [natural deduction for IPC](../natural-deduction-for-intuitionistic-propositional-logic.md), then there is a [Kripke model](../kripke-models-for-ipc.md) with finitely many states in which some state does not force $\varphi$.

## Depends on

- [Natural deduction for intuitionistic propositional logic](../natural-deduction-for-intuitionistic-propositional-logic.md)
- [Kripke models for intuitionistic propositional logic](../kripke-models-for-ipc.md)

## Proof depends on

- [Kripke completeness of intuitionistic propositional logic](../kripke-completeness-of-ipc.md)

## Expansion

The step from a countermodel to a finite one has no page. Bezhanishvili and de Jongh's notes give two routes in the proof of their Theorem 13 (pp. 18–19). The first carries out the completeness proof, with the canonical model of theories with the disjunction property (Lemma 11 and Definition 12, p. 18), inside a finite adequate set, one that contains the subformulas of each of its members; the notes leave it as Exercise 15 (p. 19), and it does not use Kripke completeness. The second filters a countermodel given by Kripke completeness, in the way filtration is done for modal logic. No page states the canonical model of IPC over an adequate set, or a filtration lemma for Kripke models for IPC; the graph's filtration pages, in the modal-logic folder, treat modal formulas. A good expansion adds a page for the step of one route, on a settled source that proves it, and lists it under `## Proof depends on`.

## Sources

- N. Bezhanishvili and D. de Jongh, *Intuitionistic Logic*, lecture notes, ILLC Prepublication Series PP-2006-25, Institute for Logic, Language and Computation, University of Amsterdam, 2006, <https://eprints.illc.uva.nl/id/eprint/200/>, Section 3.3: Theorem 13 (p. 18), whose statement says that for IPC the finite models suffice, and the paragraph of its proof on the finite model property (pp. 18–19), which obtains that property by restricting the completeness proof to a finite adequate set of formulas, or by filtration; Kripke models as in Definition 3 (p. 15).
