# Vocabulary of PDL formulas and programs

Let $A$ and $B$ be arbitrary sets of atoms and atomic programs, respectively, with their symbols distinguished by the two inclusions into the disjoint union $A \sqcup B$.

The *vocabulary* $\operatorname{voc}(\xi)$ of a [PDL formula](../propositional-dynamic-logic-pdl/formula.md) or [PDL program](../propositional-dynamic-logic-pdl/program.md) $\xi$ is the set of the atoms and the atomic programs that occur in $\xi$, at any depth, inside tests included; the constant $\bot$ is in no vocabulary. The vocabulary of a finite set $\Gamma$ of PDL formulas is the union $\operatorname{voc}(\Gamma) = \bigcup_{\varphi \in \Gamma} \operatorname{voc}(\varphi)$, which is empty when $\Gamma$ is empty.

## Remarks

The source's claims beyond the statement above. The source fixes a countably infinite set of proposition letters and a countably infinite set of atomic programs, and builds formulas from $\bot$, atoms, $\neg$, $\wedge$ and $[\alpha]$, with the other connectives defined (Section 2.1 and Definition 2.1, p. 23:6).

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Definition 7.1, p. 23:59, and Section 10.1, p. 23:81.
