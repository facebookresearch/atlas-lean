# Satisfiability of ATLsc under partial observation over concurrent game structures is undecidable

For each of the four logics $\mathrm{ATL}^*_{sc}$, $\mathrm{ATL}_{sc}$, $\mathrm{ATL}^*_{sc,0}$ and $\mathrm{ATL}_{sc,0}$, the [partial-observation satisfiability problem](atlsc-under-partial-observation.md) over finite [concurrent game structures with partial observation](concurrent-game-structure-with-partial-observation.md) (CGSOs, with $\mathrm{Mov}(q, a) = \mathcal{M}$ for all $q, a$) is undecidable: under a fixed computable Gödel numbering of state formulas, the set of codes of formulas satisfiable at some state of some finite CGSO is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source's claims beyond the statement above. Laroussinie, Markey and Sangnier state undecidability for all four logics as Theorem 16 (Section 5, p. 55), asserting it also when restricted to turn-based structures. The concurrent-structure statement is settled by their reduction from finite $\mathrm{S5}^3$ satisfiability (pp. 55–56), which adapts the full-observation undecidability results of Troquard and Walther (Section 4.2, Theorem 2 (iii) and Corollary 1, pp. 10–12, for the revocation-free fragment with $n \ge 3$ agents) and Laroussinie and Markey (Section 5.1, Corollary 17, p. 26). The source's problem fixes one observation relation for all agents (Section 5, p. 55), while the [partial-observation satisfiability problem](atlsc-under-partial-observation.md) allows one per agent; the reduction covers both versions, since [From a finite S5ⁿ model to a concurrent game structure with partial observation](s5n-model-to-cgso-satisfaction.md) builds a CGSO with uniform observation and [From a concurrent game structure with partial observation to a finite S5ⁿ model](cgso-satisfaction-to-s5n-model.md) applies to every CGSO. The sources fix no coding of formulas; the page adds the coding.

## Depends on

- [Concurrent game structures with partial observation](concurrent-game-structure-with-partial-observation.md)
- [ATLsc and its memoryless and star variants under partial observation](atlsc-under-partial-observation.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Satisfiability of the product modal logic S5ⁿ over finite models is undecidable for n ≥ 3](finite-satisfiability-of-s5n-is-undecidable.md)
- [Equivalence of finite S5ⁿ satisfiability and partial-observation ATLsc satisfiability](s5n-satisfiability-reduces-to-atlsc-cgso.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- F. Laroussinie, N. Markey and A. Sangnier, "ATLsc with partial observation", in *Proceedings of the Sixth International Symposium on Games, Automata, Logics and Formal Verification (GandALF 2015)*, Electronic Proceedings in Theoretical Computer Science 193, 2015, pp. 43–57, <https://doi.org/10.4204/EPTCS.193.4>; read as arXiv:1509.07208v1, <https://arxiv.org/abs/1509.07208v1>, which carries the published EPTCS pagination: Section 5, Theorem 16 and its proof, pp. 55–56.
- F. Laroussinie and N. Markey, "Augmenting ATL with strategy contexts", *Information and Computation* 245, 2015, pp. 98–123, <https://doi.org/10.1016/j.ic.2014.12.020> (not read; unverified); read in the [authors' copy](https://nicolas.markey.fr/cnrs/PDF/MyPapers/icomp245()-LM.pdf), 51 pp., whose page numbers are used: Section 5.1, Proposition 16 and Corollary 17, pp. 24–26.
- N. Troquard and D. Walther, "On satisfiability in ATL with strategy contexts", in *Logics in Artificial Intelligence (JELIA 2012)*, Lecture Notes in Computer Science 7519, Springer, 2012, pp. 398–410, <https://doi.org/10.1007/978-3-642-33353-8_31> (not read; unverified); read in the [authors' copy](https://www.inf.unibz.it/~ntroquard/PAPERS/TrWa12jelia.pdf), 13 pp., whose page numbers are used: Section 4.2, Theorem 2 (iii), Lemma 1 and Corollary 1, pp. 10–12.
