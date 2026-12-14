# The local translation of the reduction sentence has a finite model exactly when the reduction sentence does

Replacing each global quantifier $\exists^{=50\%}$ of the reduction sentence of an input of SHTP by a local one $\exists^{=50\%}_U$ along a fresh binary symbol $U$, and adding $\forall x\, \forall y\, U(x, y)$, gives a formula of two-variable logic with local percentage quantifiers, computable from the reduction sentence, that is finitely satisfiable exactly when the reduction sentence is.

Let $\varepsilon$ be an input of SHTP, let $\varphi^\varepsilon_{\mathrm{red}}$ be its sentence, as on [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md), and let $U$ be a binary predicate symbol that does not occur in $\varphi^\varepsilon_{\mathrm{red}}$. Let $\varphi^{\varepsilon, U}_{\mathrm{red}}$ be the formula obtained from $\varphi^\varepsilon_{\mathrm{red}}$ by replacing each subformula $\exists^{=50\%} z\, \chi$, for $z \in \{x, y\}$, by $\exists^{=50\%}_U z\, \chi$, and let

$$
\psi^\varepsilon := \forall x\, \forall y\, U(x, y) \wedge \varphi^{\varepsilon, U}_{\mathrm{red}} .
$$

Then $\psi^\varepsilon$ is a formula of [two-variable logic with local percentage quantifiers](../two-variable-logic-with-local-percentage-quantifiers.md), $\psi^\varepsilon$ is finitely satisfiable if and only if $\varphi^\varepsilon_{\mathrm{red}}$ is finitely satisfiable, each in the sense of its logic, and a [multi-stack machine](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md) computes the code of $\psi^\varepsilon$ from the code of $\varphi^\varepsilon_{\mathrm{red}}$.

The page assumes that the formulas of both logics are written over the signature with unary predicate symbols $P_0, P_1, \dots$ and binary predicate symbols $Q_0, Q_1, \dots$, that $U$ is the first binary symbol not occurring in $\varphi^\varepsilon_{\mathrm{red}}$, and that formulas are coded by natural numbers through codings computable in both directions.

## Remarks

The source states: "Note that in our proof above, all the presented formulas can be easily transformed to formulae under the local semantics of percentage quantifiers as follows. First, we introduce a fresh binary symbol $U$ and enforce it to be interpreted as the universal relation with $\forall x \forall y\, U(x, y)$. Then, we replace every occurrence of $\exists^{=50\%} x\, \varphi$ by $\exists^{=50\%}_U x\, \varphi$. Obviously, the resulting formula is $\mathrm{FO}^2$ formula with local percentage quantifiers. Thus we conclude:" (p. 36:8). The page states the transformation for the sentences $\varphi^\varepsilon_{\mathrm{red}}$, which are the formulas of the proof that the source transforms, and replaces the occurrences of $\exists^{=50\%} y$ as well as those of $\exists^{=50\%} x$. The source's satisfiability problem takes "an input formula" (p. 36:3); the page reads finite satisfiability of a formula with free variables as satisfaction under some assignment. The source gives the translation as an explicit replacement of quantifiers and leaves its computability implicit; the page adds it, with the signature, the choice of $U$ and the codings.

## Depends on

- [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md)
- [Two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md)
- [Two-variable logic with local percentage quantifiers](../two-variable-logic-with-local-percentage-quantifiers.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 2, p. 36:3, and Section 3.1.2, the paragraph before Corollary 7, p. 36:8.
