# Satisfiability of spatial multi-lane spatial logic is undecidable

Whether a formula of the spatial fragment of multi-lane spatial logic holds for some traffic snapshot, view, valuation and sensor function is undecidable, even when formulas may use the length term but not the width term.

**Theorem (Linker and Hilscher).** The satisfiability problem of spatial [MLSL](multi-lane-spatial-logic.md) is undecidable: there is no algorithm that decides, given a formula built from $\bot$, equations between terms, the atoms $\mathit{re}(c)$ and $\mathit{cl}(c)$, implication, quantification and the horizontal and vertical chop operators, whether some traffic snapshot $TS$, view $V$, valuation $\nu$ and sensor function $\Omega$ satisfy it; the sensor function is chosen with the model, as in the proof of Proposition 3.1 of the source, whose satisfying model sets the perceived lengths $\Omega_E(C, TS)$ of the cars it creates. Here formulas are finite objects: the real constants $r$ of terms are given as rational numbers. This convention is this page's own, not the source's; it loses nothing, since the reduction of Proposition 3.1 uses only lane numbers and multiples of the length $k$ of the parts of a configuration, and $k$ may be taken to be $1$. The proof (Theorem 3.2 of the source) reduces from the halting problem of two-counter machines started with both counters $0$.

The numbered-lane construction proves the result uniformly over finite lane sets: its highway must have enough lanes for the machine being encoded. The remark after Theorem 3.2 sketches a width-free adaptation, replacing the numbered-lane state code with distinct markers in a one-lane view. This does not assume that the entire underlying highway has only one lane. Spatial formulas here have no transition modalities.

## Depends on

- [Multi-lane spatial logic](multi-lane-spatial-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Two-counter machines reduce to satisfiability of spatial MLSL](two-counter-machines-reduce-to-spatial-mlsl.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- S. Linker and M. Hilscher, "Proof Theory of a Multi-Lane Spatial Logic", *Logical Methods in Computer Science* 11(3), 2015, paper 4, <https://doi.org/10.2168/LMCS-11(3:4)2015>; numbers from arXiv:1504.06986v2, <https://arxiv.org/abs/1504.06986v2>: Section 3: Proposition 3.1 (p. 13) with its proof (pp. 13–15), whose satisfying model sets the sensor function (pp. 14–15), and Theorem 3.2, with the remark following it.
