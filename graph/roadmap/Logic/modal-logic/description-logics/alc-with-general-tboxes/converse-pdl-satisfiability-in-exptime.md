# Converse-PDL satisfiability is in EXPTIME

For a finite, explicitly written [converse-PDL](converse-pdl.md) formula, it is decidable in deterministic exponential time whether it is satisfiable. The bound is in the input formula size, with atom and action identifiers written explicitly. Tests, composition, choice and iteration may combine both atomic programs and their converses; there are no other frame restrictions.

**Proof idea.** Goré and Widmann build an and–or tableau graph for the input in negation normal form. The expansion rules for states introduce successor obligations for literal-program diamonds; converse may require formulas to hold back at the predecessor, so state alternatives are recorded when its current label lacks the required formulas. The algorithm also tracks whether iterated diamond obligations can be realized. Global caching bounds the number of states by an exponential, and the analysis of the graph construction and status updates gives the deterministic exponential-time bound.

## Depends on

- [Converse-PDL formulas, programs and satisfaction](converse-pdl.md)
- [The class EXP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/exp.md)

## Proof depends on

None.

## Expansion

Separate the tableau graph and its converse and eventuality rules from the soundness, completeness, and exponential-time bounds in the cited algorithm.

## Sources

- R. Goré and F. Widmann, “Optimal and Cut-Free Tableaux for Propositional Dynamic Logic with Converse”, *IJCAR 2010*, pp. 225–239, doi:10.1007/978-3-642-14203-1_20; read as arXiv:1002.0172v2, <https://arxiv.org/pdf/1002.0172v2>, §2, Definitions 1–2 (p. 2), §3 (pp. 2–4), §4, Theorem 6 (p. 12), and Appendix A, Theorem 19 (pp. 18–20).
- K. Schild, “A correspondence theory for terminological logics: Preliminary report”, *IJCAI 1991*, pp. 466–471, <https://ijcai.org/proceedings/1991/0070.pdf>, §4, Theorem 2 (p. 468) and the exponential upper bound discussion preceding Proposition 4 (p. 469).
