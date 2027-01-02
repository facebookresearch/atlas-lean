# Satisfiability of temporal stream logic modulo theories is highly undecidable

Satisfiability of temporal stream logic formulas modulo the theory of uninterpreted functions, the theory of equality, or Presburger arithmetic is neither semi-decidable nor co-semi-decidable, and the same holds for validity.

**Theorem (Finkbeiner, Heim and Passing).** For each of the theories $T_U$ (uninterpreted functions), $T_E$ (equality) and $T_N$ (Presburger arithmetic), the problem of deciding whether a given formula of [temporal stream logic](temporal-stream-logic-modulo-theories.md) is satisfiable in the theory is neither semi-decidable nor co-semi-decidable (Theorems 4, 5 and 6 for $T_U$, $T_N$ and $T_E$); by duality (Theorem 1) the same holds for validity in the theory.

Here the formula is the input, and the cells and symbols are those occurring in it. Restricted fragments are better behaved: in $T_U$, satisfiability is decidable for formulas with only next operators and at most one top-level eventually operator, and semi-decidable for the reachability fragment and for formulas with a single cell (Section 6).

## Depends on

- [Temporal stream logic modulo theories](temporal-stream-logic-modulo-theories.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)
- [Co-recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-co-recognizable.md)

## Proof depends on

- [Totality is not recognizable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/totality-problem-for-programs/not-tm2-recognizable-total.md)
- [Totality is not co-recognizable](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/totality-problem-for-programs/not-tm2-co-recognizable-total.md)
- [Every partial recursive function is URM-computable](../../../TheoryOfComputation/equivalence-of-models/partrec-to-urm.md)
- [GOTO programs with increment, reset, and equality jumps](goto-programs.md)
- [Recognizability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [A TSL formula forces equality on encoded numerals](tsl-uninterpreted-numerals.md)
- [Universal GOTO halting reduces to TSL satisfiability over uninterpreted symbols](goto-totality-to-tsl-sat.md)
- [Satisfiable In iff not valid In not](satisfiable-in-iff-not-valid-in-not.md)

## Expansion

- A computable many-one reduction from Turing-machine totality to universal GOTO halting, establishing that the latter is neither semi-decidable nor co-semi-decidable (Appendix C, Theorem 8).
- A TSL formula in the theory of equality that makes a constant and a unary function serve as zero and successor on the encoded natural numbers, with interpreted equality as the test (Appendix C, Lemma 13).
- The general transfer theorem: TSL satisfiability is neither semi-decidable nor co-semi-decidable in any theory $T$ in which a TSL formula encodes reset to zero, increment and equality, including the case of $0$, $x+1$ and interpreted equality in $T_N$ (Appendix C, Theorem 9).

## Sources

- Bernd Finkbeiner, Philippe Heim and Noemi Passing, "Temporal stream logic modulo theories", in *Foundations of Software Science and Computation Structures (FoSSaCS 2022)*, Lecture Notes in Computer Science 13242, Springer, 2022, pp. 325–346, doi:10.1007/978-3-030-99253-8_17; read as arXiv:2104.14988v2, <https://arxiv.org/abs/2104.14988v2>: Section 5 (Theorems 4, 5 and 6 and the encoding lemma for numbers), Section 6 (Theorem 7), Appendix C (Theorem 8 on the universal halting problem for GOTO programs and Theorem 9 on high undecidability of TSL satisfiability in theories encoding reset, increment and equality) and Section 6 of arXiv:2104.14988v2.
