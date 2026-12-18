# Kripke completeness of single-axiom normal unimodal logics is undecidable

Let $\mathcal L_1$ be the set of formulas of [normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md) in the signature $\{1\}$, with the one box $\Box_1$, and write $\mathbf K_1 \oplus \{\beta\}$ for the least normal modal logic in this signature that contains $\beta \in \mathcal L_1$. No multi-stack machine [decides](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), given the code of a formula $\beta \in \mathcal L_1$, whether $\mathbf K_1 \oplus \{\beta\}$ is [Kripke complete](kripke-completeness-of-polymodal-logics.md).

The page assumes that formulas are coded by natural numbers through a Gödel numbering under which the connectives and modalities are computable on codes and the set of codes is decidable.

## Remarks

Chen and Takahashi state: "Let $\mathsf K_n$ denote the least normal $n$-modal logic and $\mathsf K = \mathsf K_1$. For a normal modal logic $L$, let $\mathsf{NExt}L$ be the lattice of all normal extensions of $L$. In the unimodal case, many properties have been shown to be undecidable in $\mathsf{NExtK}$. Thomason [27] showed the undecidability of Kripke completeness" (p. 189), where a property $P$ in a class $\mathscr C$ of logics "is *decidable* if there exists an algorithm such that, for any finitely axiomatizable logic $L \in \mathscr C$, given by its finite axiomatization, the algorithm decides whether $L$ has the property $P$." (p. 189). Holliday and Litak state: "Recall that Thomason [1982] showed that it is undecidable whether a given (finite set of) axiom(s) axiomatizes a Kripke-complete logic." (p. 26).

Thomason states: "Robert E. Woodrow showed me a way to prove that $B_1$ and $B_2$ are universal" (p. 344), for "$B_m = \{\beta \in \mathrm{Fla}_m \mid K_m(\beta) \text{ is complete}\}$" (p. 343), which [every recursively enumerable set reduces to Kripke completeness of single-axiom normal unimodal logics](kripke-completeness-is-universal-for-one-modality.md) states for $B_1$, and: "There exist recursively enumerable, non-recursive sets; such a set is not reducible to any recursive set, so no universal or co-universal set is recursive." (pp. 342–343).

The page adds the coding of formulas and the reading of decidability through multi-stack machines.

## Depends on

- [Normal polymodal logic](../completeness-undecidability/normal-polymodal-logic.md)
- [Kripke completeness of a finitely axiomatized normal polymodal logic](kripke-completeness-of-polymodal-logics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Every recursively enumerable set reduces to Kripke completeness of single-axiom normal unimodal logics](kripke-completeness-is-universal-for-one-modality.md)
- [The halting problem is recognizable by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-halting.md)
- [The halting problem is undecidable by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halting.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. K. Thomason, "Undecidability of the Completeness Problem of Modal Logic", in *Universal Algebra and Applications*, Banach Center Publications 9, PWN, Warsaw, 1982, pp. 341–345, <https://doi.org/10.4064/-9-1-341-345>; read in the publisher's scan of the printed pages, which carries the published page numbers: pp. 342–343 (no universal set is recursive), p. 343 (the sets $B_m$) and pp. 344–345 (the Addendum).
- Q. Chen and T. Takahashi, "Most Properties are Undecidable for Transitive Tense Logics", in *Advances in Modal Logic 2026 (AiML 2026)*, Electronic Proceedings in Theoretical Computer Science 447, 2026, pp. 189–202, <https://doi.org/10.4204/EPTCS.447.11>; read as <https://arxiv.org/abs/2606.31863v1>, which carries the EPTCS page numbers: Section 1, p. 189.
- W. H. Holliday and T. Litak, "Complete Additivity and Modal Incompleteness", *The Review of Symbolic Logic* 12(3), 487–535 (2019), <https://doi.org/10.1017/S1755020317000259>. Locators are to the authors' copy dated June 15, 2019, <https://arxiv.org/abs/1809.07542v2>, §6.2, p. 26.
