# Two-variable logic with local percentage quantifiers

$\mathrm{FO}^2_{\mathrm{loc}\%}$ extends two-variable first-order logic by the local percentage quantifiers $\exists^{=q\%}_R$, and its finite satisfiability problem asks whether a formula has a finite model.

Fix a purely relational signature of unary and binary predicate symbols, with equality. The formulas of $\mathrm{FO}^2_{\mathrm{loc}\%}$ are built like those of [two-variable logic](../two-variable-logic-and-its-counting-extension.md) $\mathrm{FO}^2$, from atomic formulas in the variables $x$ and $y$ with the Boolean connectives and the quantifiers $\forall z$ and $\exists z$ for $z \in \{x, y\}$, together with one more rule: if $\varphi$ is a formula, $R$ a binary predicate symbol, $q$ a rational number with $0 \le q \le 100$ and $z \in \{x, y\}$, then $\exists^{=q\%}_R z\, \varphi$ is a formula, interpreted as on [Local percentage quantifiers](local-percentage-quantifiers.md): it counts the $R$-successors $z$ of the element assigned to the other variable. Formulas are evaluated in structures with finite universes. A formula is *finitely satisfiable* if it holds, under some assignment of elements to its free variables, in some structure with a finite nonempty universe. The *finite satisfiability problem* for $\mathrm{FO}^2_{\mathrm{loc}\%}$ is the problem of deciding, given a formula, whether it is finitely satisfiable.

The page assumes that universes are nonempty.

## Remarks

The source states: "The former logic is a fragment of FO in which we can only use the variables $x$ and $y$. By allowing local and global percentage quantifiers in addition to the standard universal and existential quantifiers, we obtain the logics $\mathrm{FO}^2_{loc\%}$ and $\mathrm{FO}^2_{gl\%}$." (p. 36:4), and "The (finite) satisfiability problem is to decide whether an input formula has a (finite) model." (p. 36:3), and it works "only on structures with finite universes" (p. 36:2). The page adds that universes are nonempty.

The source's claims beyond the statement above. "Similarly, the semantics of local percentage quantifiers only makes sense if the models are finitely-branching. While we stick again to the finite structures, our results on local percentage quantifiers also can be transferred to the case of (possibly infinite) finitely-branching structures." (p. 36:2).

## Depends on

- [Two-variable logic and its counting extension](../two-variable-logic-and-its-counting-extension.md)
- [Local percentage quantifiers](local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 2, pp. 36:2–36:3, and Section 2.3, p. 36:4.
