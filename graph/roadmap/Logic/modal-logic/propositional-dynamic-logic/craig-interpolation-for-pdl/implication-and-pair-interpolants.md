# Valid implications and their unsatisfiable pairs have the same interpolants

Let the type of atoms and the type of atomic programs of [PDL formulas](../propositional-dynamic-logic-pdl/formula.md) be countably infinite, as in the source. Let $\varphi$ and $\psi$ be PDL formulas, and write $\neg\psi$ for $\psi \to \bot$. Then $\varphi \to \psi$ is valid, that is, [true](../propositional-dynamic-logic-pdl/sat.md) at every world of every [PDL model](../propositional-dynamic-logic-pdl/model.md), if and only if $\{\varphi\} \cup \{\neg\psi\}$ is unsatisfiable, that is, no world of any PDL model makes both $\varphi$ and $\neg\psi$ true. If $\varphi \to \psi$ is valid, then a PDL formula $\theta$ is an [interpolant for $\varphi \to \psi$](interpolant.md) if and only if it is an [interpolant for $\{\varphi\}$ and $\{\neg\psi\}$](interpolant-of-unsatisfiable-pair.md).

## Remarks

The source states: "Let $\varphi, \psi$ be formulas. Then $\models \varphi \to \psi$ iff $\{\varphi\} \cup \{\neg\psi\}$ is unsatisfiable. Furthermore, if $\models \varphi \to \psi$, then a formula $\theta$ is an interpolant for $\varphi \to \psi$ if and only if $\theta$ is an interpolant for $\{\varphi\}$ and $\{\neg\psi\}$." (Fact 7.7, p. 23:61), and it fixes the atoms and atomic programs once for the whole article: "Fix $F_0$ to be a countably infinite set of proposition letters and $P_0$ to be a countably infinite set of atomic programs." (Section 2.1, p. 23:6). Its formulas are built from $\bot$, atoms, $\neg$, $\wedge$ and boxes: "Other connectives $\vee$, $\to$ and $\leftrightarrow$ are defined as usual in terms of $\neg$ and $\wedge$." (Definition 2.1, p. 23:6). The page adds the reading of the source's formulas as those of the linked PDL syntax, with $\neg\chi$ for $\chi \to \bot$.

## Depends on

- [Interpolants of valid PDL implications](interpolant.md)
- [Interpolants for jointly unsatisfiable finite sets of PDL formulas](interpolant-of-unsatisfiable-pair.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)

## Proof depends on

None.

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Section 2.1 and Definition 2.1, p. 23:6, and Fact 7.7, p. 23:61.
