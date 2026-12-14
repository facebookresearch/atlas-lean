# Global percentage quantifiers

For a rational number $q$ with $0 \le q \le 100$, the global percentage quantifier $\exists^{=q\%}$ says that exactly $q$ percent of all elements of a finite structure satisfy a formula.

Let $\mathfrak M$ be a structure with a finite universe $M$ over a purely relational signature whose symbols have arity at most $2$, with equality, as for [two-variable logic](../two-variable-logic-and-its-counting-extension.md). Let $q$ be a rational number with $0 \le q \le 100$ and let $\varphi(x, y)$ be a formula whose free variables are among $x$ and $y$. For $a \in M$, write $|\varphi(x, y)|^{y/a}_{\mathfrak M}$ for the number of elements $b \in M$ such that $\varphi(x, y)$ holds in $\mathfrak M$ when $x$ is assigned $b$ and $y$ is assigned $a$. The formula $\exists^{=q\%} x\, \varphi(x, y)$ binds $x$, and

$$
\mathfrak M, y/a \models \exists^{=q\%} x\, \varphi(x, y) \quad\text{if and only if}\quad |\varphi(x, y)|^{y/a}_{\mathfrak M} = \frac{q}{100} \cdot |M| .
$$

The quantifier counts globally: it compares the number of witnesses with the size of the whole universe. When $y$ is not free in $\varphi$, the condition does not depend on $a$, and $\exists^{=q\%} x\, \varphi(x)$ holds in $\mathfrak M$ exactly when exactly $\frac{q}{100} \cdot |M|$ elements of $M$ satisfy $\varphi(x)$. The quantifier $\exists^{=q\%} y\, \varphi(x, y)$, which binds $y$, is defined in the same way with the roles of $x$ and $y$ exchanged.

## Remarks

The source states: "The *percentage quantifiers* are quantifiers of the form $\exists^{=q\%} x\, \varphi(x, y)$, where $q$ is a rational number between 0 and 100, stating that exactly $q\%$ of domain elements satisfy $\varphi(x, y)$ with $y$ known upfront. Formally: $\mathcal M, y/a \models \exists^{=q\%} x\, \varphi(x, y)$ iff $|\varphi(x, y)|^{y/a}_{\mathcal M} = \frac{q}{100} \cdot |M|$." (p. 36:3), after "for an element $a \in M$ and a formula $\varphi(x, y)$ with free variables $x$ and $y$, we write $|\varphi(x, y)|^{x/a}_{\mathcal M}$ to denote the total number of elements $b \in M$ such that $(a, b)$ satisfies $\varphi(x, y)$." (p. 36:3), and "We stress here that the above quantifiers count *globally*, i.e. they take the whole universe of $\mathcal M$ into account." (p. 36:3). It works "only on structures with finite universes over purely relational (i.e. constant- and function-free) signatures of arity $\le 2$ containing the equality predicate $=$" (pp. 36:2–36:3), and uses the quantifier with $y$ bound as well, as in $\exists^{=50\%} y\, ([\mathrm{SHalf}^{[i]}(y) \wedge \neg\mathrm{Mult}_i(x, y)] \vee A_{v_i}(y))$ (p. 36:8). The page reads $|\varphi(x, y)|^{y/a}_{\mathcal M}$ with $y$ assigned $a$ and $x$ ranging over the witnesses.

The source's claims beyond the statement above. "Percentage quantifiers for other thresholds (e.g. for $<$) are defined analogously." (p. 36:3), and "We stress here that the semantics of global percentage quantifiers makes sense only over finite domains and hence, we study the satisfiability problem over finite models only." (p. 36:2).

## Depends on

- [Two-variable logic and its counting extension](../two-variable-logic-and-its-counting-extension.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 1, p. 36:2, Section 2, pp. 36:2–36:3, Section 2.1, p. 36:3, and Section 3.1.2, p. 36:8.
