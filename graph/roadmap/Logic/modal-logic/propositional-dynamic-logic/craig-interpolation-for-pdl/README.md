# Craig interpolation for propositional dynamic logic

Propositional dynamic logic with tests has the Craig interpolation property in the standard relational semantics: when an implication between two PDL formulas is valid, a PDL formula in their common vocabulary of atoms and atomic programs is implied by the first and implies the second. The proof of Borzechowski, Gattinger, Hansen, Ramanayake, Trucco Dalmas and Venema builds on Borzechowski's 1988 thesis. It works with a cyclic tableau system for PDL whose loaded formulas mark successful repeats, splits each sequent into a left and a right component, shows the split system sound and complete, and reads interpolants off uniform closed split tableaux, through pre-interpolants and an auxiliary quasi-tableau for each cluster. The source records that the question had been open for many years and that three earlier published proof attempts were criticized in the literature or retracted.

- [Vocabulary of PDL formulas and programs](vocabulary.md)
- [Interpolants of valid PDL implications](interpolant.md)
- [Interpolants for jointly unsatisfiable finite sets of PDL formulas](interpolant-of-unsatisfiable-pair.md)
- [Valid implications and their unsatisfiable pairs have the same interpolants](implication-and-pair-interpolants.md)
- [Uniform closed split PDL-tableaux](split-pdl-tableaux.md)
- [Soundness and completeness of split PDL-tableaux](split-tableaux-soundness-and-completeness.md)
- [Uniform closed split PDL-tableaux yield interpolants](interpolants-from-split-tableaux.md)
- [Craig interpolation for propositional dynamic logic](craig-interpolation.md)

The proof uses tests to build interpolants. Whether the test-free fragment has the property is the subject of a 2026 preprint of Gattinger, which gives a test-free valid implication that, by its argument, has no test-free interpolant.

## Sources

M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Abstract and Section 1, pp. 23:1–23:5, Section 7, pp. 23:59–23:65, and Section 11, pp. 23:96–23:97. M. Gattinger, "Propositional dynamic logic without tests does not have Craig interpolation", preprint, [arXiv:2611.16759v1](https://arxiv.org/abs/2611.16759v1) (2026), Abstract, Section 4 and Theorem 19 in Section 6.
