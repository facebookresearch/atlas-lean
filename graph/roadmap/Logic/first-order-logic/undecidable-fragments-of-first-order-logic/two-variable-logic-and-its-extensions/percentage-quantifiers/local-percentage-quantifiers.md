# Local percentage quantifiers

For a binary relation symbol $R$ and a rational number $q$ with $0 \le q \le 100$, the local percentage quantifier $\exists^{=q\%}_R$ says that exactly $q$ percent of the $R$-successors of an element satisfy a formula.

Let $\mathfrak M$ be a structure with a finite universe $M$ over a purely relational signature whose symbols have arity at most $2$, with equality, as for [two-variable logic](../two-variable-logic-and-its-counting-extension.md). Let $R$ be a binary relation symbol, $q$ a rational number with $0 \le q \le 100$ and $\varphi(x, y)$ a formula whose free variables are among $x$ and $y$. For $a \in M$ and a formula $\psi(x, y)$, write $|\psi(x, y)|^{x/a}_{\mathfrak M}$ for the number of elements $b \in M$ such that $\psi(x, y)$ holds in $\mathfrak M$ when $x$ is assigned $a$ and $y$ is assigned $b$. The formula $\exists^{=q\%}_R y\, \varphi(x, y)$ binds $y$, and

$$
\mathfrak M, x/a \models \exists^{=q\%}_R y\, \varphi(x, y) \quad\text{if and only if}\quad |R(x, y) \wedge \varphi(x, y)|^{x/a}_{\mathfrak M} = \frac{q}{100} \cdot |R(x, y)|^{x/a}_{\mathfrak M} .
$$

Thus exactly $q$ percent of the $R$-successors of $a$, the elements $b$ with $(a, b) \in R^{\mathfrak M}$, satisfy $\varphi(x, y)$ when $x$ is assigned $a$ and $y$ is assigned $b$; when $a$ has no $R$-successor, both sides are $0$ and the formula holds. The quantifier $\exists^{=q\%}_R x\, \varphi(x, y)$, which binds $x$ and counts the $R$-successors of the element assigned to $y$, is defined in the same way with the roles of $x$ and $y$ exchanged.

## Remarks

The source states: "for a binary relation $R$ and a rational $q$ between 0 and 100, we define the quantifier $\exists^{=q\%}_R y\, \varphi(x, y)$, which evaluates to true whenever exactly $q\%$ of $R$-successors $y$ of $x$ satisfy $\varphi(x, y)$. Formally, $\mathcal M, x/a \models \exists^{=q\%}_R y\, \varphi(x, y)$ iff $|R(x, y) \wedge \varphi(x, y)|^{x/a}_{\mathcal M} = \frac{q}{100} \cdot |R(x, y)|^{x/a}_{\mathcal M}$." (p. 36:3), with "for an element $a \in M$ and a formula $\varphi(x, y)$ with free variables $x$ and $y$, we write $|\varphi(x, y)|^{x/a}_{\mathcal M}$ to denote the total number of elements $b \in M$ such that $(a, b)$ satisfies $\varphi(x, y)$." (p. 36:3). It works "only on structures with finite universes" (p. 36:2), and uses the quantifier with $x$ bound as well, in "we replace every occurrence of $\exists^{=50\%} x\, \varphi$ by $\exists^{=50\%}_U x\, \varphi$" (p. 36:8).

The source's claims beyond the statement above. "We define the percentage quantifiers w.r.t. $R^-$ (i.e. the inverse of $R$) and for other thresholds analogously." (p. 36:3); "Local percentage quantifiers for predicates of arity higher than two can also be defined but we will never use them." (p. 36:3, footnote 1); "Note that $R$ in the subscript of a quantifier serves the role of a “guard”." (p. 36:4, footnote 2); and "the semantics of local percentage quantifiers only makes sense if the models are finitely-branching." (p. 36:2).

## Depends on

- [Two-variable logic and its counting extension](../two-variable-logic-and-its-counting-extension.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 2.1, p. 36:3, Section 2.3, p. 36:4, and Section 3.1.2, p. 36:8.
