# Quantifier instantiation

Instantiation of quantified formulas in SMT solvers: E-matching of patterns against the terms of an E-graph, and complete instantiation for essentially uninterpreted formulas, whose relevant ground instances are the least solution of a system of set constraints.

Deciding whether an E-match exists is NP-hard, and the number of matches can be exponential in the size of the E-graph (de Moura and Bjørner, [“Efficient E-matching for SMT Solvers”](https://leodemoura.github.io/files/ematching.pdf), CADE-21, 2007, §1).

- [Instantiation patterns](instantiation-patterns.md)
- [E-matching modulo ground equations](e-matching-modulo-ground-equations.md)
- [Abstract E-matching procedure](abstract-e-matching-procedure.md)
- [Soundness and completeness of the abstract E-matcher](abstract-e-matching-correctness.md)
- [Essentially uninterpreted formulas](essentially-uninterpreted-formulas.md)
- [Projection models agree with models of the instantiation](relevant-domain-instantiation-preserves-ground-terms.md)
- [Complete instantiation for essentially uninterpreted formulas](complete-instantiation-for-essentially-uninterpreted-formulas.md)
