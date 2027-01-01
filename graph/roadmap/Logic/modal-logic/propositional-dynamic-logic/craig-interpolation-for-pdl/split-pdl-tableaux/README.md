# Split PDL-tableaux

Cyclic tableau system on split sequents used by Borzechowski, Gattinger, Hansen, Ramanayake, Trucco Dalmas and Venema to construct Craig interpolants for propositional dynamic logic with tests. The system works over PDL formulas with falsity $\bot$, proposition letters, negation $\neg$, conjunction $\wedge$ and program boxes $[\alpha]$ as primitives. Local rules handle the propositional connectives, unfold boxes and diamonds of non-atomic programs in one step while suppressing local repeats of iterations, and load or unload leading sequences of boxes on atomic diamonds; modal rules project basic components along a loaded atomic program; and stopping conditions turn loaded-path repeats and free repeats into leaves. Uniformity synchronizes local rule choices on loaded components once the unloaded component is basic.

- [PDL formulas and programs with negation and conjunction](pdl-syntax-neg-and.md)
- [Kripke semantics for PDL with negation and conjunction](pdl-semantics-neg-and.md)
- [Shallow tests of a PDL program](shallow-tests.md)
- [Shallow subprograms of a PDL program](shallow-subprograms.md)
- [Box sequence of a list of PDL programs](box-sequence.md)
- [Single negation and Fischer–Ladner closure for PDL](fischer-ladner-closure.md)
- [Basic sets of PDL formulas](basic-set.md)
- [Sequents and tableaux over a set of inference rules](tableau-over-rules.md)
- [Test profiles and signature formulas](test-profile.md)
- [Box unfolding for PDL programs](box-unfolding.md)
- [Diamond execution pairs for PDL programs](diamond-unfolding-pairs.md)
- [Diamond unfolding for PDL programs](diamond-unfolding.md)
- [Loaded PDL programs and formulas](loaded-formulas.md)
- [Loaded box sequence of a list of PDL programs](loaded-box-sequence.md)
- [Loaded diamond unfolding for PDL programs](loaded-diamond-unfolding.md)
- [Projection of a sequent under an atomic program](projection.md)
- [Closed and open sequents](closed-sequent.md)
- [Split sequents](split-sequent.md)
- [Split tableaux over a set of inference rules](split-tableau.md)
- [Local split rules and local split PDL-tableaux](local-split-rules.md)
- [Split modal rules and split PDL-rules](split-modal-rules.md)
- [Closed nodes, repeats, companions and loaded-path repeats in split tableaux](split-repeat.md)
- [Split PDL-tableaux and closed split PDL-tableaux](split-pdl-tableau.md)
- [Uniform split PDL-tableaux](uniform-split-pdl-tableau.md)

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026 (not read; unverified); read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4) (25 November 2026), which carries the journal's typesetting and page numbers: Section 2, pp. 23:6–23:12, Section 3, pp. 23:13–23:35, Section 4.1, pp. 23:35–23:37, and Section 8, pp. 23:65–23:68.
