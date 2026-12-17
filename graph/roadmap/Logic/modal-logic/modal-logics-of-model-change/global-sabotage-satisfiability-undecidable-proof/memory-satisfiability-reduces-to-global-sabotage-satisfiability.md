# Memory satisfiability reduces to global sabotage satisfiability

Let $\varphi$ be a formula of the [monomodal memory logic](../monomodal-memory-logic.md) $\mathcal{ML}(\mathsf r,\mathsf k)$
in [proper normal form](../memory-logic-proper-normal-form.md) in which the letter $s$ does not occur, and let
$\tau(\varphi)$ be its [translation into global sabotage logic](global-sabotage-translation.md). Then $\varphi$ is
satisfiable, at some world of some model with initially empty memory, if and only if $\tau(\varphi)$ is satisfiable in
[$\mathcal{ML}(\langle gsb\rangle)$](../relation-changing-modal-logics.md).

## Depends on

- [Monomodal memory logic](../monomodal-memory-logic.md)
- [Relation-changing modal logics](../relation-changing-modal-logics.md)
- [Proper normal form of a memory-logic formula](../memory-logic-proper-normal-form.md)
- [Translation of memory logic into global sabotage logic](global-sabotage-translation.md)

## Proof depends on

- [The structure formula gives nearby worlds an $s$-successor](structure-gives-marking-successors.md)
- [A world that one global sabotage step leaves without $s$-successors had exactly one](unique-marking-successor.md)
- [Delete rel](../delete-rel.md)
- [Update valuation](../update-valuation.md)

## Remarks

In the journal's proof, from a model of $\tau(\varphi)$ one keeps the worlds where $s$ fails and argues by induction
on subformulas of bounded modal depth, the memory corresponding to the deleted marking edges; the remember case uses
the uniqueness of the marking successor. Conversely, from a model of $\varphi$ one adds a single $s$-world with an edge
from every world and argues by the same induction.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, read in the [author-hosted 2018 copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf), not the version of record: §4.2.1, Lemma 29 and its proof, pp. 19–20.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)), the conference version: §4, Lemma 2 and its proof, p. 9.
