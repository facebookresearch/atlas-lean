# Uniform closed split PDL-tableaux yield interpolants

Let the sets of proposition letters and atomic programs of [PDL formulas and programs with negation and conjunction](split-pdl-tableaux/pdl-syntax-neg-and.md) be countably infinite, as in the source. If a [split sequent](split-pdl-tableaux/split-sequent.md) $\Gamma_1;\Gamma_2$ has a [uniform](split-pdl-tableaux/uniform-split-pdl-tableau.md) [closed split PDL-tableau](split-pdl-tableaux/split-pdl-tableau.md), then it has an interpolant: a formula $\theta$ of the same syntax with $\operatorname{voc}(\theta) \subseteq \operatorname{voc}(\Gamma_1) \cap \operatorname{voc}(\Gamma_2)$ (where $\operatorname{voc}$ collects the proposition letters and atomic programs occurring in a formula or finite set of formulas, as in [Vocabulary of PDL formulas and programs](vocabulary.md)) that is [true](split-pdl-tableaux/pdl-semantics-neg-and.md) at every world of every [PDL model](../propositional-dynamic-logic-pdl/model.md) at which every formula of $\Gamma_1$ is true, and false at every world of every PDL model at which every formula of $\Gamma_2$ is true. Here a [loaded formula](split-pdl-tableaux/loaded-formulas.md) has the vocabulary of its unloaded version and counts as true where that version is.

## Depends on

- [PDL formulas and programs with negation and conjunction](split-pdl-tableaux/pdl-syntax-neg-and.md)
- [Kripke semantics for PDL with negation and conjunction](split-pdl-tableaux/pdl-semantics-neg-and.md)
- [Loaded PDL programs and formulas](split-pdl-tableaux/loaded-formulas.md)
- [Split sequents](split-pdl-tableaux/split-sequent.md)
- [Split PDL-tableaux and closed split PDL-tableaux](split-pdl-tableaux/split-pdl-tableau.md)
- [Uniform split PDL-tableaux](split-pdl-tableaux/uniform-split-pdl-tableau.md)
- [Interpolants for jointly unsatisfiable finite sets of PDL formulas](interpolant-of-unsatisfiable-pair.md)
- [Vocabulary of PDL formulas and programs](vocabulary.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)

## Proof depends on

- [Soundness and completeness of split PDL-tableaux](split-tableaux-soundness-and-completeness.md)

## Expansion

The source proves the theorem by induction on the number of nodes of the tableau (p. 23:93), with three lemmas as its cases, and a sound expansion states them and the constructions they use as pages. Lemma 9.1 (p. 23:72) reads an interpolant off a single closed node. Lemma 9.2 (pp. 23:72–23:73) builds one at a root that forms a singleton cluster from interpolants at its children; it uses the soundness of split tableaux. Lemma 9.3 (p. 23:73) builds one at the root of a proper cluster from interpolants at the cluster's exits. Its proof needs the clusters of a split PDL-tableau, the maximal strongly connected sets of nodes once each loaded-path repeat is joined to its companion (Definitions 4.14–4.17, pp. 23:40–23:41, and Definition 8.6, p. 23:67), which an expansion can relate to [Strongly connected vertices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected.md); the exits of a cluster and its properties (Definition 8.14 and Lemma 8.15, pp. 23:68–23:69); the regions of a cluster and their interpolants (Lemma 9.4, Definition 9.6 and Lemma 9.7, p. 23:74); the quasi-tableau of a cluster and its order (Definitions 9.8, 9.10 and 9.11 and Lemma 9.12, pp. 23:76–23:77); the formulas $\theta_\Delta$ (Definition 9.13 and Lemma 9.14, p. 23:78); the language of pre-interpolants and its normal forms (Definitions 9.15–9.16 and Fact 9.17, p. 23:79); the pre-interpolants and the interpolant of the cluster (Definitions 9.18 and 9.20, pp. 23:80–23:81), whose discussion in Remark 9.19 (pp. 23:80–23:81) uses the laws of [Box of a test](../propositional-dynamic-logic-pdl/sat-box-test.md), [Box of a choice](../propositional-dynamic-logic-pdl/sat-box-choice.md) and [Unfolding the box of an iteration](../propositional-dynamic-logic-pdl/sat-box-star-unfold.md); and their correctness, by Lemma 10.1 for the vocabulary (p. 23:81), Lemma 10.3 for the left component (p. 23:83) and Lemma 10.8 for the right component (p. 23:92), with the distance of Definition 10.4 and Lemmas 10.5–10.7 (pp. 23:85–23:89). An expansion relates formulas of the source's syntax ([PDL formulas and programs with negation and conjunction](split-pdl-tableaux/pdl-syntax-neg-and.md), with $\to$ defined from $\neg$ and $\wedge$, Definition 2.1, p. 23:6) to [PDL formulas](../propositional-dynamic-logic-pdl/formula.md), as [Craig interpolation for propositional dynamic logic](craig-interpolation.md) needs; for components with no loaded formulas, $\theta$ is then an [interpolant for $\Gamma_1$ and $\Gamma_2$](interpolant-of-unsatisfiable-pair.md).

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Section 2.1, p. 23:6, Section 7.2, p. 23:61, Theorem 8.13, p. 23:68, Section 9, pp. 23:72–23:81, and Section 10.1 with the proof of Theorem 8.13, pp. 23:81–23:94.
