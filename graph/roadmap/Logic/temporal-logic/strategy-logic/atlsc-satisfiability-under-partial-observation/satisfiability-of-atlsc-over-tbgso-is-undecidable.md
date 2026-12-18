# Satisfiability of ATLsc under partial observation over turn-based game structures is undecidable

For each of the four logics $\mathrm{ATL}^*_{sc}$, $\mathrm{ATL}_{sc}$, $\mathrm{ATL}^*_{sc,0}$ and $\mathrm{ATL}_{sc,0}$, the [turn-based partial-observation satisfiability problem](atlsc-under-partial-observation.md) over finite [turn-based game structures with partial observation](concurrent-game-structure-with-partial-observation.md) (TBGSOs) is undecidable: under a fixed computable Gödel numbering of state formulas, the set of codes of formulas satisfiable at some state of some finite TBGSO is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Laroussinie, Markey and Sangnier state this as Theorem 16 (Section 5, p. 55), contrasting it with the decidability of turn-based $\mathrm{ATL}^*_{sc}$ satisfiability under full observation (Laroussinie and Markey, Section 5.2, pp. 26–27; Laroussinie and Markey 2013 (not read; unverified)). For the general CGSO case, see [Satisfiability of ATLsc under partial observation over concurrent game structures is undecidable](satisfiability-of-atlsc-over-cgsos-is-undecidable.md). The source fixes no coding of formulas; the page adds the coding.

## Depends on

- [Concurrent game structures with partial observation](concurrent-game-structure-with-partial-observation.md)
- [ATLsc and its memoryless and star variants under partial observation](atlsc-under-partial-observation.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of the product modal logic S5ⁿ over finite models is undecidable for n ≥ 3](finite-satisfiability-of-s5n-is-undecidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The printed proof of Theorem 16 in Laroussinie, Markey and Sangnier (Section 5, pp. 55–56) leaves three gaps in the turn-based case:

1. In Section 2.3 (pp. 47–48), Theorem 6 states that every CGSO $\mathcal{C}$ can be transformed into a TBGSO $\mathcal{T}$ with a logspace formula translation $\varphi \mapsto \widetilde{\varphi}$ such that $\mathcal{C}, q \models_\varnothing \varphi \iff \mathcal{T}, q \models_\varnothing \widetilde{\varphi}$, preserving uniformity; however, the paper only sketches the two-player state construction (Figure 2), gives neither an explicit formula for $\widetilde{\varphi}$ nor a proof of Theorem 6, and states Theorem 6 only for $\mathrm{ATL}^*_{sc}$ (not for $\mathrm{ATL}_{sc}$, $\mathrm{ATL}^*_{sc,0}$ or $\mathrm{ATL}_{sc,0}$).
2. In the forward direction (p. 55), the printed proof keeps the formula $\langle{\cdot}\overline{\varnothing}{\cdot}\rangle \widehat{\Phi}$ and invokes Theorem 6 to obtain a TBGSO, without passing to the translated formula $\widetilde{\varphi}$ that Theorem 6 is stated for.
3. The printed converse (pp. 55–56) treats only the single-step formula, whose strategy quantifiers are evaluated at the single initial state $q$.

A good expansion supplies a settled source that explicitly defines and proves a CGSO-to-TBGSO translation for all four logics and proves both directions of the reduction for the translated formula over TBGSOs (or gives another settled undecidability reduction for TBGSOs across all four logics).

## Sources

- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 2.3 (Theorem 6 and Figure 2, pp. 47–48) and Section 5 (Theorem 16 and its proof, pp. 55–56).
- F. Laroussinie and N. Markey, "Augmenting ATL with strategy contexts", *Information and Computation* 245, 2015, pp. 98–123, <https://doi.org/10.1016/j.ic.2014.12.020> (not read; unverified); read in the [authors' copy](https://nicolas.markey.fr/cnrs/PDF/MyPapers/icomp245()-LM.pdf), 51 pp., whose page numbers are used: Section 5.1 (Proposition 16, pp. 24–26) and Section 5.2 (decidability of turn-based satisfiability under full observation, pp. 26–27).
