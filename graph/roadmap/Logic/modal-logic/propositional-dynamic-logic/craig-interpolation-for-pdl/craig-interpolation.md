# Craig interpolation for propositional dynamic logic

Let the type of atoms and the type of atomic programs of [PDL formulas](../propositional-dynamic-logic-pdl/formula.md) and [PDL programs](../propositional-dynamic-logic-pdl/program.md) be countably infinite, as in the source; programs include tests. For all PDL formulas $\varphi$ and $\psi$ such that $\varphi \to \psi$ is valid, that is, [true](../propositional-dynamic-logic-pdl/sat.md) at every world of every [PDL model](../propositional-dynamic-logic-pdl/model.md), there is an [interpolant](interpolant.md) for $\varphi \to \psi$: a PDL formula $\theta$ with $\operatorname{voc}(\theta) \subseteq \operatorname{voc}(\varphi) \cap \operatorname{voc}(\psi)$, for the [vocabulary](vocabulary.md) of atoms and atomic programs, such that $\varphi \to \theta$ and $\theta \to \psi$ are valid.

## Remarks

The source states: "PDL has the Craig Interpolation Property. That is, for all formulas $\varphi$ and $\psi$ such that $\models \varphi \to \psi$, there exists an interpolant for $\varphi \to \psi$." (Theorem 7.3, p. 23:59). It fixes the atoms and atomic programs once for the whole article: "Fix $F_0$ to be a countably infinite set of proposition letters and $P_0$ to be a countably infinite set of atomic programs." (Section 2.1, p. 23:6). Its formulas are built from $\bot$, atoms, $\neg$, $\wedge$ and boxes: "Other connectives $\vee$, $\to$ and $\leftrightarrow$ are defined as usual in terms of $\neg$ and $\wedge$." (Definition 2.1, p. 23:6). The page adds the reading of the source's formulas as those of the linked PDL syntax, with $\neg\chi$ for $\chi \to \bot$ and $\chi_1 \wedge \chi_2$ for $\neg(\chi_1 \to \neg\chi_2)$.

The source's claims beyond the statement above. "The proof is constructive and we show how to compute interpolants." (Abstract, p. 23:1).

## Depends on

- [Interpolants of valid PDL implications](interpolant.md)
- [Vocabulary of PDL formulas and programs](vocabulary.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](../propositional-dynamic-logic-pdl/program.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

- [Valid implications and their unsatisfiable pairs have the same interpolants](implication-and-pair-interpolants.md)
- [Soundness and completeness of split PDL-tableaux](split-tableaux-soundness-and-completeness.md)
- [Uniform closed split PDL-tableaux yield interpolants](interpolants-from-split-tableaux.md)

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Abstract, p. 23:1, Section 2.1 and Definition 2.1, p. 23:6, Theorem 7.3, p. 23:59, and the proof of Theorem 7.3 in Section 10.1, p. 23:94.
