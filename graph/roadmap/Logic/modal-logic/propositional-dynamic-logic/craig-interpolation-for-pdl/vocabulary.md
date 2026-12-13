# Vocabulary of PDL formulas and programs

The *vocabulary* $\operatorname{voc}(\xi)$ of a [PDL formula](../propositional-dynamic-logic-pdl/formula.md) or [PDL program](../propositional-dynamic-logic-pdl/program.md) $\xi$ is the set of the atoms and the atomic programs that occur in $\xi$, at any depth, inside tests included; the constant $\bot$ is in no vocabulary. The vocabulary of a finite set $\Gamma$ of PDL formulas is the union $\operatorname{voc}(\Gamma) = \bigcup_{\varphi \in \Gamma} \operatorname{voc}(\varphi)$, which is empty when $\Gamma$ is empty.

## Remarks

The source's definition reads: "The vocabulary $\operatorname{voc}(\xi)$ of $\xi$ is defined as the set of atomic formulas and atomic programs occurring in $\xi$." (Definition 7.1, p. 23:59). Its proof of the vocabulary condition recalls it as: "Recall that $\operatorname{voc}(\Gamma)$ is the set of atomic programs and proposition letters occurring in formulas in the sequent $\Gamma$" (Section 10.1, p. 23:81).

## Depends on

- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL programs](../propositional-dynamic-logic-pdl/program.md)

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Definition 7.1, p. 23:59, and Section 10.1, p. 23:81.
