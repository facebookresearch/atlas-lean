# Soundness and completeness of split PDL-tableaux

Let the type of atoms and the type of atomic programs of [PDL formulas](../propositional-dynamic-logic-pdl/formula.md) be countably infinite, as in the source. For every split sequent $\Gamma_1;\Gamma_2$ of [Uniform closed split PDL-tableaux](split-pdl-tableaux.md), whose formulas are in the source's syntax and are read through the translation that the expansion of that node fixes, the following are equivalent:

1. no world of any [PDL model](../propositional-dynamic-logic-pdl/model.md) makes every formula of $\Gamma_1 \cup \Gamma_2$ [true](../propositional-dynamic-logic-pdl/sat.md), a loaded formula counting as true where its unloaded version is;
2. there is a closed split PDL-tableau for $\Gamma_1;\Gamma_2$;
3. there is a uniform closed split PDL-tableau for $\Gamma_1;\Gamma_2$.

## Remarks

The source states: "For all split sequents $\Gamma_1 ; \Gamma_2$, the following statements are equivalent: (1) $\Gamma_1 \cup \Gamma_2$ is not satisfiable; (2) there is a closed split tableau for $\Gamma_1 ; \Gamma_2$; (3) there is a uniform, closed split tableau for $\Gamma_1 ; \Gamma_2$." (Theorem 8.16, p. 23:69). It fixes the atoms and atomic programs once for the whole article: "Fix $F_0$ to be a countably infinite set of proposition letters and $P_0$ to be a countably infinite set of atomic programs." (Section 2.1, p. 23:6).

## Depends on

- [Uniform closed split PDL-tableaux](split-pdl-tableaux.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)

## Expansion

The source proves the implications (2) ⇒ (1), (1) ⇒ (2), (1) ⇒ (3) and (3) ⇒ (2) (pp. 23:69–23:72), and gives the first two as sketches that adapt its proofs for unsplit PDL-tableaux. A sound expansion states the following as pages. For soundness, (2) ⇒ (1): the local soundness and invertibility of the split local rules (Lemma 8.4, p. 23:66, from Lemmas 3.14, 3.23 and 3.35, pp. 23:21–23:33), whose proofs can link, where they use them, the box laws of the existing pages [Box of a sequential composition](../propositional-dynamic-logic-pdl/sat-box-seq.md), [Box of a choice](../propositional-dynamic-logic-pdl/sat-box-choice.md), [Unfolding the box of an iteration](../propositional-dynamic-logic-pdl/sat-box-star-unfold.md) and [Box of a test](../propositional-dynamic-logic-pdl/sat-box-test.md); the split versions of Lemmas 5.2 and 5.3 (pp. 23:43–23:44); and the induction of Theorem 5.1 (p. 23:43) on the order $<_c$ of Definition 4.15 (p. 23:40). For completeness, (1) ⇒ (2): the split tableau game $\mathcal{G}_s(\Gamma_1;\Gamma_2)$, the finiteness of its matches and its determinacy (as Lemma 6.11 and Corollary 6.12, p. 23:53), which an expansion can relate to [Zermelo determinacy of finite two-person win-lose games](../../../../GameTheory/noncooperative-games/von-neumann-s-minimax-theorem/extensive-form-and-sequence-form/perfect-information-refinements/zermelo-determinacy-of-finite-two-person-win-lose-games.md), strategy trees and pre-states (as Definitions 6.8, 6.10 and 6.13, pp. 23:51–23:54), saturated sets and model graphs (Definitions 6.2–6.4, p. 23:48), the Truth Lemma (Lemma 6.5, p. 23:48), the split Lemmas 6.18s, 6.19s and 6.20s (p. 23:70) and Theorem 6.21 (p. 23:58). For (1) ⇒ (3), the game $\mathcal{G}_t(\Gamma_1;\Gamma_2)$, which restricts Prover's choices as uniformity requires, using a fixed order on the formulas of the Fischer–Ladner closure of $\Gamma_1 \cup \Gamma_2$ (p. 23:71). The unsplit statement, Theorem 4.11 (p. 23:39), whose two directions are Theorems 5.1 and 6.1, is a natural page of its own.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Section 2.1, p. 23:6, Theorem 8.16 and its proof, Section 8.2, pp. 23:69–23:72, and Sections 5 and 6, pp. 23:43–23:58.
