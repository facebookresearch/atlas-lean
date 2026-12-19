# Soundness and completeness of split PDL-tableaux

Let the sets of proposition letters and atomic programs of [PDL formulas and programs with negation and conjunction](split-pdl-tableaux/pdl-syntax-neg-and.md) be countably infinite, as in the source. For every [split sequent](split-pdl-tableaux/split-sequent.md) $\Gamma_1;\Gamma_2$ (which by definition has at most one pair $(i,\neg\xi)$ with $i \in \{1,2\}$ and a negated [loaded formula](split-pdl-tableaux/loaded-formulas.md) $\neg\xi \in \Gamma_i$, $\xi \in \underline{\mathcal{F}}$), the following are equivalent:

1. no world of any [PDL model](../propositional-dynamic-logic-pdl/model.md) makes every formula of $\Gamma_1 \cup \Gamma_2$ [true](split-pdl-tableaux/pdl-semantics-neg-and.md), a negated loaded sequent entry $\neg\xi$ ($\xi \in \underline{\mathcal{F}}$) counting as true where its unloaded version $(\neg\xi)^- = \neg(\xi^-)$ is;
2. $\Gamma_1;\Gamma_2$ has a [closed split PDL-tableau](split-pdl-tableaux/split-pdl-tableau.md);
3. $\Gamma_1;\Gamma_2$ has a [uniform](split-pdl-tableaux/uniform-split-pdl-tableau.md) [closed split PDL-tableau](split-pdl-tableaux/split-pdl-tableau.md).

## Depends on

- [PDL formulas and programs with negation and conjunction](split-pdl-tableaux/pdl-syntax-neg-and.md)
- [Kripke semantics for PDL with negation and conjunction](split-pdl-tableaux/pdl-semantics-neg-and.md)
- [Loaded PDL programs and formulas](split-pdl-tableaux/loaded-formulas.md)
- [Split sequents](split-pdl-tableaux/split-sequent.md)
- [Split PDL-tableaux and closed split PDL-tableaux](split-pdl-tableaux/split-pdl-tableau.md)
- [Uniform split PDL-tableaux](split-pdl-tableaux/uniform-split-pdl-tableau.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)

## Expansion

The source proves the implications (2) ⇒ (1), (1) ⇒ (2), (1) ⇒ (3) and (3) ⇒ (2) (pp. 23:69–23:72), and gives the first two as sketches that adapt its proofs for unsplit PDL-tableaux. A sound expansion states the following as pages. For soundness, (2) ⇒ (1): Lemma 8.4 (p. 23:66, from Lemmas 3.14, 3.23 and 3.35, pp. 23:21–23:33), by which each split local rule is locally sound and invertible, and whose proofs can link, where they use them, the box laws of the existing pages [Box of a sequential composition](../propositional-dynamic-logic-pdl/sat-box-seq.md), [Box of a choice](../propositional-dynamic-logic-pdl/sat-box-choice.md), [Unfolding the box of an iteration](../propositional-dynamic-logic-pdl/sat-box-star-unfold.md) and [Box of a test](../propositional-dynamic-logic-pdl/sat-box-test.md); Lemmas 5.2 and 5.3 in split form (pp. 23:43–23:44); and the induction of Theorem 5.1 (p. 23:43) on the order $<_c$ of Definition 4.15 (p. 23:40). For completeness, (1) ⇒ (2): the split tableau game $\mathcal{G}_s(\Gamma_1;\Gamma_2)$, the finiteness of its matches and its determinacy (as Lemma 6.11 and its Corollary 6.12, p. 23:53), which an expansion can relate to [Zermelo determinacy of finite two-person win-lose games](../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-information-refinements/zermelo-determinacy-of-finite-two-person-win-lose-games.md), strategy trees and pre-states (as Definitions 6.8, 6.10 and 6.13, pp. 23:51–23:54), saturated sets and model graphs (Definitions 6.2–6.4, p. 23:48), the Truth Lemma (Lemma 6.5, p. 23:48), the split Lemmas 6.18s, 6.19s and 6.20s (p. 23:70) and Theorem 6.21 (p. 23:58). For (1) ⇒ (3), the game $\mathcal{G}_t(\Gamma_1;\Gamma_2)$, which restricts Prover's choices as uniformity requires, using a fixed order on the formulas of the Fischer–Ladner closure of $\Gamma_1 \cup \Gamma_2$ (p. 23:71). The unsplit statement, Theorem 4.11 (p. 23:39), whose two directions are Theorems 5.1 and 6.1, is a natural page of its own. An expansion relates formulas of the source's syntax ([PDL formulas and programs with negation and conjunction](split-pdl-tableaux/pdl-syntax-neg-and.md), with $\to$ defined from $\neg$ and $\wedge$, Definition 2.1, p. 23:6) to [PDL formulas](../propositional-dynamic-logic-pdl/formula.md), as [Craig interpolation for propositional dynamic logic](craig-interpolation.md) needs; for components with no loaded formulas, an interpolant $\theta$ is then an [interpolant for $\Gamma_1$ and $\Gamma_2$](interpolant-of-unsatisfiable-pair.md).

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Section 2.1, p. 23:6, Theorem 8.16 and its proof, Section 8.2, pp. 23:69–23:72, and Sections 5 and 6, pp. 23:43–23:58.
