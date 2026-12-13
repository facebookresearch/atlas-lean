# Interpolants of valid PDL implications

Let $\varphi$ and $\psi$ be [PDL formulas](../propositional-dynamic-logic-pdl/formula.md) such that $\varphi \to \psi$ is *valid*: it is [true](../propositional-dynamic-logic-pdl/sat.md) at every world of every [PDL model](../propositional-dynamic-logic-pdl/model.md). An *interpolant* for $\varphi \to \psi$ is a PDL formula $\theta$ whose [vocabulary](vocabulary.md) satisfies $\operatorname{voc}(\theta) \subseteq \operatorname{voc}(\varphi) \cap \operatorname{voc}(\psi)$ and such that $\varphi \to \theta$ and $\theta \to \psi$ are both valid.

## Remarks

The source defines validity as follows: "We say $\varphi$ is semantically valid (written $\models \varphi$), if for all pointed models $(M, v)$, we have that $M, v \Vdash \varphi$." (Definition 2.14, p. 23:10). Its definition of interpolants reads: "Let $\varphi$ and $\psi$ be PDL formulas such that $\models \varphi \to \psi$. An interpolant for $\varphi \to \psi$ is a formula $\theta$ such that $\operatorname{voc}(\theta) \subseteq \operatorname{voc}(\varphi) \cap \operatorname{voc}(\psi)$, $\models \varphi \to \theta$, and $\models \theta \to \psi$ hold." (Definition 7.2, p. 23:59). Its formulas are built from $\bot$, atoms, $\neg$, $\wedge$ and boxes: "Other connectives $\vee$, $\to$ and $\leftrightarrow$ are defined as usual in terms of $\neg$ and $\wedge$." (Definition 2.1, p. 23:6). The page adds the reading of the source's formulas as those of the linked PDL syntax, in which $\to$ is primitive.

## Depends on

- [Vocabulary of PDL formulas and programs](vocabulary.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Definition 2.1, p. 23:6, Definition 2.14, p. 23:10, and Definition 7.2, p. 23:59.
