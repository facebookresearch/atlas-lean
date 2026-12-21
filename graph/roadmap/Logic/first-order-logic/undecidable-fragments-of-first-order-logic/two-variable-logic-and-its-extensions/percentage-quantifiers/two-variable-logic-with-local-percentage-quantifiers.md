# Two-variable logic with local percentage quantifiers

$\mathrm{FO}^2_{\mathrm{loc}\%}$ extends two-variable first-order logic by the local percentage quantifiers $\exists^{=q\%}_R$, and its finite satisfiability problem asks whether a formula has a finite model.

Fix a purely relational signature of unary and binary predicate symbols, with equality. The formulas of $\mathrm{FO}^2_{\mathrm{loc}\%}$ are built like those of [two-variable logic](../two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$, from atomic formulas in the variables $x$ and $y$ with the Boolean connectives and the quantifiers $\forall z$ and $\exists z$ for $z \in \{x, y\}$, together with one more rule: if $\varphi$ is a formula, $R$ a binary predicate symbol, $q$ a rational number with $0 \le q \le 100$ and $z \in \{x, y\}$, then $\exists^{=q\%}_R z\, \varphi$ is a formula, interpreted as on [Local percentage quantifiers](local-percentage-quantifiers.md): it counts the $R$-successors $z$ of the element assigned to the other variable. Formulas are evaluated in structures with finite universes. A formula is *finitely satisfiable* if it holds, under some assignment of elements to its free variables, in some structure with a finite nonempty universe. The *finite satisfiability problem* for $\mathrm{FO}^2_{\mathrm{loc}\%}$ is the problem of deciding, given a formula, whether it is finitely satisfiable.

The page assumes that universes are nonempty.

## Remarks

The logic is the $\mathrm{FO}^2_{loc\%}$ of Section 2.3 of the source, obtained from the fragment of FO in the two variables $x$ and $y$ by allowing local percentage quantifiers beside the universal and existential ones (p. 36:4); the source's (finite) satisfiability problem asks whether a given formula has a (finite) model (p. 36:3), and it considers finite structures only (p. 36:2). The page adds that universes are nonempty.

The source's claims beyond the statement above. The semantics of local percentage quantifiers is meaningful only on finitely branching models; the source keeps to finite structures, but says that its results on local percentage quantifiers carry over to finitely branching structures, which may be infinite (p. 36:2).

## Depends on

- [Two-variable logic and its counting extension](../two-variable-logic-and-its-counting-extension.md)
- [Local percentage quantifiers](local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 2, pp. 36:2–36:3, and Section 2.3, p. 36:4.
