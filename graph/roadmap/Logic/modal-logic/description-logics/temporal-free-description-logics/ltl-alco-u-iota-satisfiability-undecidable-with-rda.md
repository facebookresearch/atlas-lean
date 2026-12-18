# Formula satisfiability for LTL over ALCO with the universal role and definite descriptions is undecidable under the rigid designator assumption

Partial and total satisfiability of [$\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ formulas](ltl-alco-u-iota-concepts-and-formulas.md) over traces that satisfy the [rigid designator assumption](rigid-designator-assumption.md) are undecidable: no multi-stack machine decides, given an $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ formula $\varphi$, whether $\varphi$ is [satisfied at instant $0$](ltl-alco-u-iota-semantics.md) in some [partial trace](partial-and-total-traces.md) that satisfies the rigid designator assumption, and no multi-stack machine decides whether $\varphi$ is satisfied at instant $0$ in some total trace that satisfies it. In such traces an individual name that denotes at some instant denotes the same element at every instant, while the value of a definite description $\iota C$ at an instant, the unique element of $C$ there if there is one, may change from instant to instant.

The page assumes that the concept names, role names and individual names are indexed by the natural numbers, that a formula is written as a bitstring in which each name is given by its kind and the binary numeral of its index, and that these bitstrings are coded by natural numbers in the standard way; undecidable means that the set of codes of the formulas satisfiable in this sense over partial traces, and the set of codes of those satisfiable over total traces, are not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states, as Theorem 2 (Section 2, p. 4), that formula satisfiability is undecidable in $\mathrm{LTL}_{\mathcal{ALCO}_u}$ without the RDA and in $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ with the RDA, and adds that total satisfiability is already undecidable. [Formula satisfiability for LTL over ALCO with the universal role is undecidable without the rigid designator assumption](ltl-alco-u-satisfiability-undecidable-without-rda.md) states the first part of the theorem. The source does not say how inputs are written; the page adds the coding above.

The source's claims beyond the statement above. The source says that similar results hold for $\mathrm{LTL}^f_{\mathcal{ALCO}_u^\iota}$, interpreted on finite traces, by the standard translation of temporal description logics into first-order temporal logic (its reference [27]) and the reduction of satisfiability in that logic from finite to infinite traces (its reference [33]) (Section 2, p. 4).

## Depends on

- [Concepts and formulas of LTL over ALCO with the universal role and definite descriptions](ltl-alco-u-iota-concepts-and-formulas.md)
- [Partial and total traces over the natural numbers](partial-and-total-traces.md)
- [The rigid designator assumption for traces](rigid-designator-assumption.md)
- [Values, extensions and satisfaction in a partial trace](ltl-alco-u-iota-semantics.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

Neither source prints a proof. The refereed source refers its proofs to the extended version and says only that the proof of Theorem 2 rests on the work of Degtyarev et al., its reference [31] (Section 2, p. 4). The extended version, an unrefereed preprint, states as Corollary 1 the undecidability of formula satisfiability under the RDA for $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ and for $\mathrm{LTL}^f_{\mathcal{ALCO}_u^\iota}$ (Section 5, p. 15). Before it, the extended version says that keeping the RDA does not restore decidability for the temporal description logics with definite descriptions, since definite descriptions whose values change over time can take over from non-rigid nominals the encoding of increments and decrements of the counters, and that the result is proved for total interpretations and so holds for partial interpretations as well (Section 5, p. 15); it gives no construction. The missing prerequisite is a settled reduction of an undecidable problem, such as the halting problem for two-counter machines started with both counters at $0$, to satisfiability of $\mathrm{LTL}_{\mathcal{ALCO}_u^\iota}$ formulas over total traces, and one over partial traces, that satisfy the rigid designator assumption. The lead the extended version names is the reduction it gives for [the companion result](ltl-alco-u-satisfiability-undecidable-without-rda.md) without that assumption, with definite descriptions in place of the non-rigid individual names.

## Sources

- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Abstract)", in O. Kutz, C. Lutz and A. Ozaki (eds.), *Proceedings of the 36th International Workshop on Description Logics (DL 2023)*, CEUR Workshop Proceedings 3515, 2023, paper 4 of the extended abstracts; read in the open-access PDF at <https://ceur-ws.org/Vol-3515/abstract-4.pdf>, which has 7 pages and no printed page numbers, counted here from its first page: Theorem 2 with the sentences around it, Section 2, p. 4.
- A. Artale and A. Mazzullo, "Non-Rigid Designators in Epistemic and Temporal Free Description Logics (Extended Version)", [arXiv:2308.08640v1](https://arxiv.org/abs/2308.08640v1), 2023, unrefereed: Corollary 1 and the sentences before it, Section 5, p. 15.
