# Satisfiability of counting CTL with diagonal constraints is undecidable

Whether some Kripke structure satisfies a counting CTL formula is undecidable once constraints may compare two counts with coefficients $\pm 1$, even without Boolean combinations of constraints.

**Theorem (Laroussinie, Meyer and Petonnet).** The [satisfiability problem](counting-ctl.md) for CCTL$_{\pm 1}$ is undecidable: the set of CCTL$_{\pm 1}$ formulas $\Phi$, whose constraints are single linear constraints with coefficients in $\{-1, 1\}$, such that some [Kripke structure](counting-ctl.md), finite with a total transition relation, has a state satisfying $\Phi$, is not [decidable by a multi-stack machine](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

Here the atomic propositions are $p_0, p_1, p_2, \ldots$, indexed by the natural numbers, and formulas, which are finite, are encoded as natural numbers by a standard Gödel numbering, primitive recursive in both directions. This convention is this page's own, as the source fixes neither. The source proposes a reduction from the halting problem of two-counter machines started with both counters $0$ (Theorem 5.1 and its proof); the proof here uses the [corrected reduction](two-counter-halting-to-cctl-satisfiability.md), whose formula adds the conjunct $q_1$ for the first instruction.

## Remarks

The source's claims beyond the statement above.

- Satisfiability is undecidable for CCTL$_{\pm}$ too, and for every logic of the family that admits diagonal constraints (Section 5, p. 20).
- Without diagonal constraints, satisfiability is 2EXPTIME-complete for every logic from CCTL$_1$ to CCTL$_\wedge$ (Theorem 5.2, p. 20).
- Under the cumulative semantics of Section 6.2 (Definition 6.16, p. 29), satisfiability is 2EXPTIME-complete for every variant from CCTL$^c_1$ to CCTL$^c_\wedge$ and undecidable for CCTL$^c_{\pm 1}$ (Theorem 6.24, p. 32).

## Depends on

- [Counting CTL](counting-ctl.md)
- [Satisfiable](satisfiable.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter halting reduces to satisfiability of counting CTL with diagonal constraints](two-counter-halting-to-cctl-satisfiability.md)
- [Two-counter machines are universal](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- F. Laroussinie, A. Meyer and E. Petonnet, *Counting CTL*, Logical Methods in Computer Science 9(1), 2013, paper 3, <https://doi.org/10.2168/LMCS-9(1:3)2013>; numbers from arXiv:1211.4651v4, <https://arxiv.org/abs/1211.4651v4>: Section 5, p. 20, for the satisfiability problem, Theorem 5.1 and its proof, and Theorem 5.2; Section 6.2, Definition 6.16, p. 29, and Theorem 6.24, p. 32.
