# The global bridge translation preserves memory satisfiability in one direction

Let $\varphi$ be a formula of the [monomodal memory logic](../monomodal-memory-logic.md) $\mathcal{ML}(\mathsf r,\mathsf k)$
in [proper normal form](../memory-logic-proper-normal-form.md) in which the letter $s$ does not occur, and let
$\tau(\varphi)$ be its [translation into global bridge logic](global-bridge-translation.md). If $\varphi$ is satisfiable,
at some world of some model with initially empty memory, then $\tau(\varphi)$ is satisfiable in
[$\mathcal{ML}(\langle gbr\rangle)$](../relation-changing-modal-logics.md).

The source also states the converse. For this translation it fails when no world satisfies $s$: let
$\varphi$ be the negation of the proper normal form of "remember the current world, then test that it is
known". It is unsatisfiable, but $\tau(\varphi)$ holds at the only world of a model with one world, no
edges and empty valuation of $s$, because no added edge can mark that world. An equivalence needs a
revised translation that also requires an $s$-world to be available; it is still to be stated.

## Depends on

- [Monomodal memory logic](../monomodal-memory-logic.md)
- [Relation-changing modal logics](../relation-changing-modal-logics.md)
- [Proper normal form of a memory-logic formula](../memory-logic-proper-normal-form.md)
- [Translation of memory logic into global bridge logic](global-bridge-translation.md)

## Proof depends on

- [Add rel](../add-rel.md)
- [Update valuation](../update-valuation.md)
- [Global bridge witnesses for marking an unmarked world](global-bridge-marking-witnesses.md)

## Expansion


The marking-witness lemma shows that, at an unmarked world, any global bridge step making $\Diamond s$ true must add an edge from that world to an $s$-world. Prove the implication above by the depth-bounded induction, following the journal’s Lemma 29 (§4.2.1, pp. 19–20). For a converse, first correct the translation: Definition 34 (§4.2.2, p. 22) rules out nearby $s$-worlds but does not require one to exist anywhere, so a requirement that an $s$-world is available has to be added. Then state and prove the converse for the revised translation. Also show that the proper-normal-form rewrite is effective.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Satisfiability for relation-changing logics,” *Journal of Logic and Computation* 28(7):1443–1470, 2018, <https://doi.org/10.1093/logcom/exy022>, read in the [author-hosted 2018 copy](https://carlosareces.github.io/content/papers/files/jlc18.pdf), not the version of record: §4.2.2, “Global Bridge,” Lemma 35, p. 22, proved there as an easier version of Lemma 29.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)), the conference version: §4, “Global Bridge,” Lemma 5, p. 12.
