# Satisfiability of spatial multi-lane spatial logic is undecidable

Whether a formula of the spatial fragment of multi-lane spatial logic holds for some set of lanes, traffic snapshot, view, valuation and sensor function is undecidable.

**Theorem (Linker and Hilscher).** Satisfiability for spatial [MLSL](multi-lane-spatial-logic.md) is undecidable: there is no algorithm that decides, given a formula built from $\bot$, equations between terms, the atoms $\mathit{re}(c)$ and $\mathit{cl}(c)$, implication, quantification and the horizontal and vertical chop operators, whether some set of lanes $\{0, \ldots, N\}$ with $N \ge 1$, traffic snapshot $TS$ over these lanes, view $V$, valuation $\nu$ and sensor function $\Omega$ satisfy it. The lane set and the sensor function are chosen with the model. Formulas are finite objects here: the real constants $r$ of terms are rational numbers.

## Remarks

The source's claims beyond the statement above.

- *Length alone.* The fragment that uses the length term $\ell$ but not the width term $\omega$ is already undecidable (remark after Theorem 3.2, p. 15).
- *EMLSL.* For the full logic EMLSL, which adds modalities for snapshot transitions, the source gives a labelled natural deduction system and proves it sound (Section 4, p. 15, and Theorem 4.5, p. 21).

## Expansion

A good expansion adds a page with a reduction to the satisfiability of spatial MLSL from halting of two-counter machines started with both counters at $0$; the source's Proposition 3.1 and its proof (Section 3, pp. 10–15), which adapt the Duration Calculus encoding of Zhou, Hansen and Sestoft (STACS 93), are the place to start.

## Depends on

- [Multi-lane spatial logic](multi-lane-spatial-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md): undecidability of halting from zero counters.
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md): transfer along the reduction.
- The reduction from two-counter halting, a distinct prerequisite with no page here; see `## Expansion`.

## Sources

- S. Linker and M. Hilscher, "Proof Theory of a Multi-Lane Spatial Logic", *Logical Methods in Computer Science* 11(3), 2015, paper 4, <https://doi.org/10.2168/LMCS-11(3:4)2015>; numbers from arXiv:1504.06986v2, <https://arxiv.org/abs/1504.06986v2>: Theorem 3.2 (Section 3, p. 15) and the remark following it; Section 3, pp. 11–13, whose formulas use only lane numbers, $0$, $1$ and integer multiples of the part length $k$, which may be $1$, for the rational constants; Section 4, p. 15, and Theorem 4.5, p. 21, for the remark on EMLSL.
