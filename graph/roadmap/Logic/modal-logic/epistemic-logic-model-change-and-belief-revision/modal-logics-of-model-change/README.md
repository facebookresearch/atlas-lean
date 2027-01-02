# Modal logics of model change

Modal logics with operators that delete points or change links of a model, such as stepwise removal, and the complexity of their satisfiability problems.

- [MLSR satisfaction and satisfiability](mlsr-semantics.md)
- [Modal logic of stepwise removal](modal-logic-of-stepwise-removal.md)
- [Satisfiability of stepwise removal logic](stepwise-removal-satisfiability/README.md)
- [Arrow update logic and arbitrary arrow update logic](arrow-update-logic-and-arbitrary-arrow-update.md)
- [Operator](operator.md)
- [Formula](formula-3.md)
- [Uses Only](uses-only-2.md)
- [Fragment](fragment.md)
- [Modal Logic](modal-logic.md)
- [Sabotage Logic](sabotage-logic.md)
- [Bridge Logic](bridge-logic.md)
- [Swap Logic](swap-logic.md)
- [Edges](edges.md)
- [Delete Edges](delete-edges.md)
- [Add Edges](add-edges.md)
- [Swap Edges](swap-edges.md)
- [Of Basic](of-basic-3.md)
- [Semantics](semantics.md)
- [Satisfiable](satisfiable-3.md)
- [Relation-changing modal logics](relation-changing-modal-logics.md)
- [Undecidability of arbitrary arrow update logic](arbitrary-arrow-update-logic-undecidability/README.md)
- [Monomodal memory logic](monomodal-memory-logic.md)
- [Proper normal form of a memory-logic formula](memory-logic-proper-normal-form.md)
- [Every memory-logic formula has an equivalent formula in proper normal form](memory-logic-proper-normal-form-equivalent.md)
- [Modal depth of a memory-logic formula](memory-logic-modal-depth.md)
- [Monomodal memory logic satisfiability is undecidable](monomodal-memory-satisfiability-undecidable.md)
- [Local sabotage satisfiability is undecidable](local-sabotage-satisfiability-undecidable.md)
- [Memory satisfiability reduces to local sabotage satisfiability](memory-to-local-sabotage.md)
- [A local sabotage formula for a world with its own spy world](spy-clusters-in-local-sabotage-logic.md)
- [Global sabotage satisfiability is undecidable](global-sabotage-satisfiability-undecidable.md)
- [Global sabotage expresses that a world has exactly one successor with a given letter](unique-successor-by-global-sabotage.md)
- [Translation of memory logic into global sabotage logic](global-sabotage-translation.md)
- [A depth-indexed memory invariant for the global deletion translation](a-depth-indexed-memory-invariant-for-the-global-deletion-translation.md)
- [Pointed model transfer for arbitrary memory formulas with empty initial memory](pointed-model-transfer-for-arbitrary-memory-formulas-with-empty-initial-memory.md)
- [Local bridge satisfiability is undecidable](local-bridge-satisfiability-undecidable.md)
- [Memory satisfiability reduces to local bridge satisfiability](memory-to-local-bridge.md)
- [A local bridge formula for exactly one isolated spy world](isolated-spy-world-in-local-bridge-logic.md)
- [Global bridge satisfiability is undecidable](global-bridge-satisfiability-undecidable.md)
- [Global bridge satisfiability is undecidable: the steps](global-bridge-satisfiability-undecidable-proof/README.md)
- [Local swap satisfiability is undecidable](local-swap-satisfiability-undecidable.md)
- [The switch frame for local swap](switch-frame-for-local-swap.md)
- [Memory satisfiability reduces to local swap satisfiability](memory-to-local-swap.md)
- [Global swap satisfiability is undecidable](global-swap-satisfiability-undecidable.md)
- [Public announcements](public-announcements/README.md)
- [Announcement elimination](announcement-elimination/README.md)
- [Update valuation](update-valuation.md)
- [Delete rel](delete-rel.md)
- [Add rel](add-rel.md)
- [Reverse rel](reverse-rel.md)
- [Uses Only of Basic](uses-only-of-basic.md)
- [Satisfies of Basic](satisfies-of-basic.md)
- [Model](model.md)
- [Formula](formula-2.md)
- [Top](top.md)
- [Box](box.md)
- [All Removals](all-removals.md)
- [Difference](difference.md)
- [Of Basic](of-basic-2.md)
- [Embedding of the basic modal language at an index](of-basic-at.md)
- [Of Kripke](of-kripke.md)
- [Relational models with indexed accessibility relations](rel-model.md)
- [Kripke models as constant-indexed relational models](of-kripke-2.md)
- [Deletion submodel](delete-point.md)
- [Satisfies In](satisfies-in.md)
- [Satisfies](satisfies-2.md)
- [Satisfiable](satisfiable-2.md)
- [Satisfies In box iff](satisfies-in-box-iff.md)
- [Satisfies In all Removals iff](satisfies-in-all-removals-iff.md)
- [Satisfies In difference iff](satisfies-in-difference-iff.md)
- [Satisfies of Basic](satisfies-of-basic-2.md)

## Undecidability and the hybrid-logic translations

Satisfiability is undecidable for each of the six single-relation extensions of basic modal
logic obtained by adding just one local or global sabotage, bridge or swap operator. In
contrast, satisfiability in the basic modal language is decidable (Fervari, Theorem 1.2.9).
The monomodal results use satisfiability for a memory logic whose memory starts empty.

The GandALF survey recalls undecidability of the six logics in §1 rather than reproducing the
proofs. For global sabotage, Löding and Rohde's earlier theorem is **multimodal**: for
unrestricted satisfiability their starting problem is their modified $\mathrm{PCP}^\infty$,
which permits either a finite or an infinite solution, with a prescribed initial pair that
cannot be reused (§5, Theorems 8(3) and 9). This is distinct from the monomodal reduction.
For local swap, the survey credits Areces, Fervari and Hoffmann's journal article *Swap Logic*;
Fervari's PhD thesis gives the memory-logic reductions for the three local operators in Chapter 5.
The survey also cites Martel's Master's thesis beside these sources.

The survey's translations go in the other direction: from relation-changing logics to
$\mathcal{HL}(\mathsf E,\downarrow)$, with the universal modality and the down-arrow binder.
For local sabotage and local swap the translation needs only $\mathcal{HL}(:,\downarrow)$,
which the survey identifies as a reduction class of first-order logic. The survey uses the
hybrid translations to identify decidable fragments; they are not the reductions used for the
six undecidability results.

## Sources

- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Relation-Changing Logics as Fragments of Hybrid Logics,” *GandALF 2016*, EPTCS 226, pp. 16–29, <https://doi.org/10.4204/EPTCS.226.2> ([proceedings PDF](https://cgi.cse.unsw.edu.au/~eptcs/Published/GandALF2016/Proceedings.pdf)): §1, p. 17 and refs. [7], [16], [21], [22], p. 29; §2, p. 19; §3, p. 19; §4, Theorems 1–3, pp. 21–23; §6, pp. 25–26; §7, Theorem 4, p. 27.
- C. Löding and P. Rohde, “Model Checking and Satisfiability for Sabotage Modal Logic,” *FST TCS 2003*, LNCS 2914, pp. 302–313, <https://doi.org/10.1007/978-3-540-24597-1_26> ([proceedings PDF](https://archive.org/download/springer_10.1007-b94618/10.1007-b94618.pdf)): §5, pp. 308–313, especially Theorem 8(3), p. 312, and Theorem 9, p. 313.
- R. A. Fervari, *Relation-Changing Modal Logics*, accepted PhD thesis, Universidad Nacional de Córdoba, 2014 ([thesis PDF](https://meals-project.eu/sites/default/files/thesis_0.pdf)): Theorem 1.2.9, p. 10; Chapter 5, pp. 53–63.
- C. Areces, R. Fervari, G. Hoffmann and M. Martel, “Undecidability of Relation-Changing Modal Logics,” *Dynamic Logic: New Trends and Applications* (DALI 2017), LNCS 10669, 2018, pp. 1–16, <https://doi.org/10.1007/978-3-319-73579-5_1> ([proceedings PDF](https://www.informatik.uni-bremen.de/tdki/research/papers/2017/dali17.pdf)): §1, p. 2, and §4, Theorem 2, p. 6.
- The GandALF survey’s additional historical references: C. Areces, R. Fervari and G. Hoffmann, “Swap Logic,” *Logic Journal of the IGPL* 22(2), 2014, pp. 309–332, <https://doi.org/10.1093/jigpal/jzt030> (ref. [7]); M. Martel, *On the Undecidability of Relation-Changing Logics*, Master’s thesis, Universidad Nacional de Río Cuarto, 2015 (ref. [22]).

- [Apply Base Update eq apply Update](apply-base-update-eq-apply-update.md)

- [Realize after](realize-after.md)

- [Realize all Updates](realize-all-updates.md)

- [Realize all Updates apply Update](realize-all-updates-apply-update.md)
