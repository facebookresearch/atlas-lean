# Kripke completeness of single-axiom normal unimodal logics is undecidable

Let $\mathcal L_1$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1\}$, with the one box $\Box_1$, and write $\mathbf K_1 \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_1$. No multi-stack machine [decides](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\beta \in \mathcal L_1$, whether $\mathbf K_1 \oplus \{\beta\}$ is [Kripke complete](kripke-completeness-of-polymodal-logics.md).

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable.

## Remarks

The source's claims beyond the statement above. Thomason's Addendum reports that $B_1$ and $B_2$ are universal (pp. 344–345), for the sets $B_m$ of p. 343; [every recursively enumerable set reduces to Kripke completeness of single-axiom normal unimodal logics](kripke-completeness-is-universal-for-one-modality.md) states this for $B_1$. Thomason also observes that recursively enumerable sets that are not recursive exist and that such a set reduces to no recursive set, so that no recursive set is universal or co-universal (pp. 342–343). Chen and Takahashi call a property decidable in a class of logics when one algorithm decides, for every finitely axiomatizable logic of the class presented by a finite axiomatization, whether that logic has the property (p. 189); they (p. 189) and Holliday and Litak (p. 26) credit the undecidability of Kripke completeness to Thomason.

The page adds the coding of formulas and the reading of decidability through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recursively enumerable set reduces to Kripke completeness of single-axiom normal unimodal logics](kripke-completeness-is-universal-for-one-modality.md)
- [The halting problem is recognizable by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: pp. 342–343 (no universal set is recursive), p. 343 (the sets $B_m$) and pp. 344–345 (the Addendum).
- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, <https://doi.org/10.4204/EPTCS.447.11>; read as <https://arxiv.org/abs/2606.31863v1>, which carries the EPTCS page numbers: Section 1, p. 189.
- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors' copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, §6.2, p. 26.
