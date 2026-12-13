# Uniform closed split PDL-tableaux yield interpolants

Let the type of atoms and the type of atomic programs of [PDL formulas](../propositional-dynamic-logic-pdl/formula.md) be countably infinite, as in the source. If a split sequent $\Gamma_1;\Gamma_2$ has a uniform closed split PDL-tableau, as in [Uniform closed split PDL-tableaux](split-pdl-tableaux.md), whose formulas are in the source's syntax and are read through the translation that the expansion of that node fixes, then it has an interpolant: a formula $\theta$ of the same syntax with $\operatorname{voc}(\theta) \subseteq \operatorname{voc}(\Gamma_1) \cap \operatorname{voc}(\Gamma_2)$, for the [vocabulary](vocabulary.md) of atoms and atomic programs, that is [true](../propositional-dynamic-logic-pdl/sat.md) at every world of every [PDL model](../propositional-dynamic-logic-pdl/model.md) at which every formula of $\Gamma_1$ is true, and false at every world of every PDL model at which every formula of $\Gamma_2$ is true. Here a loaded formula has the vocabulary of its unloaded version and counts as true where that version is. When neither component contains a loaded formula, such a $\theta$ is an [interpolant for $\Gamma_1$ and $\Gamma_2$](interpolant-of-unsatisfiable-pair.md).

## Remarks

The source states: "Let $T$ be a uniform, closed split PDL-tableau for $\Gamma_1 ; \Gamma_2$. Then $\Gamma_1 ; \Gamma_2$ has an interpolant." (Theorem 8.13, p. 23:68), and "Thus, an interpolant for $\Sigma_1 ; \Sigma_2$ is an interpolant for $\Sigma_1$ and $\Sigma_2$ as per Definition 7.6." (Section 7.2, p. 23:61). It fixes the atoms and atomic programs once for the whole article: "Fix $F_0$ to be a countably infinite set of proposition letters and $P_0$ to be a countably infinite set of atomic programs." (Section 2.1, p. 23:6).

## Depends on

- [Uniform closed split PDL-tableaux](split-pdl-tableaux.md)
- [Interpolants for jointly unsatisfiable finite sets of PDL formulas](interpolant-of-unsatisfiable-pair.md)
- [Vocabulary of PDL formulas and programs](vocabulary.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

- [Soundness and completeness of split PDL-tableaux](split-tableaux-soundness-and-completeness.md)

## Expansion

The source proves the theorem by induction on the number of nodes of the tableau (p. 23:93), with three lemmas as its cases, and a sound expansion states them and the constructions they use as pages. Lemma 9.1 (p. 23:72) reads an interpolant off a single closed node. Lemma 9.2 (pp. 23:72–23:73) builds one at a root that forms a singleton cluster from interpolants at its children; it uses the soundness of split tableaux. Lemma 9.3 (p. 23:73) builds one at the root of a proper cluster from interpolants at the cluster's exits. Its proof needs the clusters of a split PDL-tableau, the maximal strongly connected sets of nodes once each loaded-path repeat is joined to its companion (Definitions 4.14–4.17, pp. 23:40–23:41, and Definition 8.6, p. 23:67), which an expansion can relate to [Strongly connected vertices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/strongly-connected-components/strongly-connected.md); the exits of a cluster and its properties (Definition 8.14 and Lemma 8.15, pp. 23:68–23:69); the regions of a cluster and their interpolants (Lemma 9.4, Definition 9.6 and Lemma 9.7, p. 23:74); the quasi-tableau of a cluster and its order (Definitions 9.8, 9.10 and 9.11 and Lemma 9.12, pp. 23:76–23:77); the formulas $\theta_\Delta$ (Definition 9.13 and Lemma 9.14, p. 23:78); the language of pre-interpolants and its normal forms (Definitions 9.15–9.16 and Fact 9.17, p. 23:79); the pre-interpolants and the interpolant of the cluster (Definitions 9.18 and 9.20, pp. 23:80–23:81), whose discussion in Remark 9.19 (pp. 23:80–23:81) uses the laws of [Box of a test](../propositional-dynamic-logic-pdl/sat-box-test.md), [Box of a choice](../propositional-dynamic-logic-pdl/sat-box-choice.md) and [Unfolding the box of an iteration](../propositional-dynamic-logic-pdl/sat-box-star-unfold.md); and their correctness, by Lemma 10.1 for the vocabulary (p. 23:81), Lemma 10.3 for the left component (p. 23:83) and Lemma 10.8 for the right component (p. 23:92), with the distance of Definition 10.4 and Lemmas 10.5–10.7 (pp. 23:85–23:89).

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Section 2.1, p. 23:6, Section 7.2, p. 23:61, Theorem 8.13, p. 23:68, Section 9, pp. 23:72–23:81, and Section 10.1 with the proof of Theorem 8.13, pp. 23:81–23:94.
