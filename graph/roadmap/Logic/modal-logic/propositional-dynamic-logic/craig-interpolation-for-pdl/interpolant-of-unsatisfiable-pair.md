# Interpolants for jointly unsatisfiable finite sets of PDL formulas

Let $\Gamma_1$ and $\Gamma_2$ be finite sets of [PDL formulas](../propositional-dynamic-logic-pdl/formula.md) such that $\Gamma_1 \cup \Gamma_2$ is unsatisfiable: no world of any [PDL model](../propositional-dynamic-logic-pdl/model.md) makes every formula of $\Gamma_1 \cup \Gamma_2$ [true](../propositional-dynamic-logic-pdl/sat.md). An *interpolant* for $\Gamma_1$ and $\Gamma_2$ is a PDL formula $\theta$ such that

- $\operatorname{voc}(\theta) \subseteq \operatorname{voc}(\Gamma_1) \cap \operatorname{voc}(\Gamma_2)$, for the [vocabulary](vocabulary.md) of formulas and of finite sets of formulas;
- $\theta$ is true at every world of every PDL model at which every formula of $\Gamma_1$ is true; and
- $\theta$ is false at every world of every PDL model at which every formula of $\Gamma_2$ is true.

## Remarks

The source's definition reads: "Let $\Gamma_1$ and $\Gamma_2$ be two sequents such that $\Gamma_1 \cup \Gamma_2$ is unsatisfiable. An interpolant for $\Gamma_1$ and $\Gamma_2$ is a formula $\theta$ such that: $\operatorname{voc}(\theta) \subseteq \operatorname{voc}(\Gamma_1) \cap \operatorname{voc}(\Gamma_2)$, $\Gamma_1 \models \theta$, and $\Gamma_2 \models \neg\theta$." (Definition 7.6, p. 23:60). There "A sequent is a finite set of formulas." (Section 2.3, p. 23:11), and "We say that $\varphi$ is a (local) semantic consequence of $X$ (written $X \models \varphi$), if for all pointed models $(M, v)$, if $M, v \Vdash X$ then $M, v \Vdash \varphi$." (Definition 2.14, p. 23:10). The source also writes the pair as a split sequent: "Thus, an interpolant for $\Sigma_1 ; \Sigma_2$ is an interpolant for $\Sigma_1$ and $\Sigma_2$ as per Definition 7.6." (Section 7.2, p. 23:61).

## Depends on

- [Vocabulary of PDL formulas and programs](vocabulary.md)
- [PDL formulas](../propositional-dynamic-logic-pdl/formula.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Satisfaction of PDL formulas](../propositional-dynamic-logic-pdl/sat.md)

## Sources

- M. Borzechowski, M. Gattinger, H. H. Hansen, R. Ramanayake, F. Trucco Dalmas and Y. Venema, "Propositional dynamic logic has Craig interpolation: a tableau-based proof", *Logical Methods in Computer Science* 22(4:23), 2026, pp. 23:1–23:106, doi:10.46298/LMCS-22(4:23)2026; read as [arXiv:2503.13276v4](https://arxiv.org/abs/2503.13276v4), which carries the journal's typesetting and page numbers: Definition 2.14, p. 23:10, Section 2.3, p. 23:11, Definition 7.6, p. 23:60, and Section 7.2, p. 23:61.
