# Two-variable logic with global percentage quantifiers

$\mathrm{FO}^2_{\mathrm{gl}\%}$ extends two-variable first-order logic by the global percentage quantifiers $\exists^{=q\%}$, and its finite satisfiability problem asks whether a formula has a finite model.

Fix a purely relational signature of unary and binary predicate symbols, with equality. The formulas of $\mathrm{FO}^2_{\mathrm{gl}\%}$ are built like those of [two-variable logic](../two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$, from atomic formulas in the variables $x$ and $y$ with the Boolean connectives and the quantifiers $\forall z$ and $\exists z$ for $z \in \{x, y\}$, together with one more rule: if $\varphi$ is a formula, $q$ a rational number with $0 \le q \le 100$ and $z \in \{x, y\}$, then $\exists^{=q\%} z\, \varphi$ is a formula, interpreted as on [Global percentage quantifiers](global-percentage-quantifiers.md). Formulas are evaluated in structures with finite universes. A formula is *finitely satisfiable* if it holds, under some assignment of elements to its free variables, in some structure with a finite nonempty universe; for a sentence, a formula without free variables, this means that it has a finite model. The *finite satisfiability problem* for $\mathrm{FO}^2_{\mathrm{gl}\%}$, or for a set of its formulas, is the problem of deciding, given such a formula, whether it is finitely satisfiable.

The page assumes that universes are nonempty.

## Remarks

The logic is the $\mathrm{FO}^2_{gl\%}$ of Section 2.3 of the source, obtained from the fragment of FO in the two variables $x$ and $y$ by allowing global percentage quantifiers beside the universal and existential ones (p. 36:4). The source's structures have finite universes and purely relational signatures, without constants or function symbols, of arity at most $2$, equality included (pp. 36:2–36:3), and its (finite) satisfiability problem asks whether a given formula has a (finite) model (p. 36:3). The page adds that universes are nonempty.

The source's claims beyond the statement above. Global percentage quantifiers are meaningful only over finite domains, so the source studies satisfiability over finite models alone (p. 36:2).

## Depends on

- [Two-variable logic and its counting extension](../two-variable-logic-and-its-counting-extension.md)
- [Global percentage quantifiers](global-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 2, pp. 36:2–36:3, and Section 2.3, p. 36:4.
