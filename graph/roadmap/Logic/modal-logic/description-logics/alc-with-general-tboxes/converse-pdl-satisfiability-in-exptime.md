# Converse-PDL satisfiability is in EXPTIME

For a finite, explicitly written [converse-PDL](converse-pdl.md) formula, it is decidable in deterministic exponential time whether it is satisfiable. The bound is in the input formula size, with atom and action identifiers written explicitly. Tests, composition, choice and iteration may combine both atomic programs and their converses; there are no other frame restrictions.

**Proof idea.** Goré and Widmann build an and–or tableau graph for the input in negation normal form. The expansion rules for states introduce successor obligations for literal-program diamonds; converse may require formulas to hold back at the predecessor, so state alternatives are recorded when its current label lacks the required formulas. The algorithm also tracks whether iterated diamond obligations can be realized. Global caching bounds the number of states by an exponential, and the analysis of the graph construction and status updates gives the deterministic exponential-time bound.

## Depends on

- [Converse-PDL formulas, programs and satisfaction](converse-pdl.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

- [Fischer–Ladner closure for PDL](../../propositional-dynamic-logic/fischer-ladner-closure.md)
- [Closure rules for the Fischer–Ladner set of a PDL formula](../../propositional-dynamic-logic/fischer-ladner-closure-rules.md)
- [Possibility in PDL](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/dia.md)
- [Box of a sequential composition](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat-box-seq.md)
- [Box of a choice](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat-box-choice.md)
- [Box of a test](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat-box-test.md)
- [Unfolding the box of an iteration](../../propositional-dynamic-logic/propositional-dynamic-logic-pdl/sat-box-star-unfold.md)

## Expansion

Separate the following prerequisites for the cited tableau algorithm:

- **Labels.** Specify a truth-preserving conversion to negation normal form, including formulas inside tests. Relate the resulting tableau labels to the Fischer–Ladner closure of the input, with a sign for truth or falsity on each formula. For each action $a$, the literals $a$ and $a^{-}$ are distinct syntactic labels.
- **Tableau graph.** Specify the and–or nodes, the criterion for reusing a cached state, the local rules for Boolean connectives and compound programs, and the successor obligations for literal diamonds.
- **Converse.** Specify the alternatives when a successor requires a formula absent from its predecessor’s label. The relations for $a$ and $a^{-}$ must be inverses, not independent relations.
- **Eventualities.** Specify the status updates and acceptance condition for iterated diamonds, distinguishing a finite realization (possibly in zero steps) from indefinite postponement around a cycle.
- **Correctness.** Separate soundness (an accepted input is satisfiable) from completeness (every satisfiable input is accepted).
- **Running time.** Bound the number and encoded size of possible label formulas, the cost of constructing the whole graph including non-state nodes, and the number and cost of status updates. The total time, including normalization, must be at most $2^{p(n)}$ for some polynomial $p$, where $n$ counts the entire input including identifiers.

## Sources

- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; read as arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definitions 1–2 (p. 2), §3 (pp. 2–4), §4, Theorem 6 (p. 12), and Appendix A, Theorem 19 (pp. 18–20).
- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §4, Theorem 2 (p. 468) and the exponential upper bound discussion preceding Proposition 4 (p. 469).
