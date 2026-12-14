# The sentence for an entry u = 1 holds exactly when one element carries the variable's predicate

For a unary predicate $A_u$, the sentence $\exists x\, A_u(x) \wedge \forall x\, \forall y\, ((A_u(x) \wedge A_u(y)) \to x = y)$ holds in a structure exactly when exactly one element satisfies $A_u$.

Let $\varepsilon$ be an input of SHTP with an entry $\varepsilon_i$ of the form $u_i = 1$, and let $\varphi_{u_i = 1}$ be its sentence, as on [Well-prepared structures for an input of SHTP](well-prepared-structures.md). For every structure $\mathfrak M$ with a finite universe $M$ over a signature containing $A_{u_i}$,

$$
\mathfrak M \models \varphi_{u_i = 1} \quad\text{if and only if}\quad |A_{u_i}^{\mathfrak M}| = 1 .
$$

## Remarks

The source states: "**Fact 2.** $\mathcal M \models \varphi_{u_i=1}$ *holds iff there is exactly one element in $\mathcal M$ satisfying $A_u(x)$.*" (p. 36:7), and proves it in the full version: "An immediate consequence of the semantics of $\mathrm{FO}^2_{gl\%}$." (Appendix B.2, p. 17).

## Depends on

- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, Fact 2, p. 36:7.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.2, p. 17.
