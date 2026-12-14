# In a structure split into halves, a percentage quantifier expresses that two sets in different halves have the same size

If exactly half of the elements of a finite structure satisfy $\mathit{Half}$, the elements satisfying $R$ lie in that half and those satisfying $J$ lie outside it, then $\exists^{=50\%} x\, ((\mathit{Half}(x) \wedge \neg R(x)) \vee J(x))$ holds exactly when $R$ and $J$ have the same number of elements.

Let $\mathfrak M$ be a structure with a finite universe $M$ and let $\mathit{Half}$, $R$ and $J$ be unary predicate symbols. Call $\mathfrak M$ *$(\mathit{Half}, R, J)$-separated* if

1. exactly half of the elements of $M$ satisfy $\mathit{Half}$, that is, $|\mathit{Half}^{\mathfrak M}| = \frac{1}{2}|M|$,
2. every element that satisfies $R$ satisfies $\mathit{Half}$, and
3. no element that satisfies $J$ satisfies $\mathit{Half}$.

Let $\varphi_{\mathrm{eq}}(\mathit{Half}, R, J)$ be the sentence $\exists^{=50\%} x\, \big((\mathit{Half}(x) \wedge \neg R(x)) \vee J(x)\big)$ of [two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md). If $\mathfrak M$ is $(\mathit{Half}, R, J)$-separated, then

$$
\mathfrak M \models \varphi_{\mathrm{eq}}(\mathit{Half}, R, J) \quad\text{if and only if}\quad |R^{\mathfrak M}| = |J^{\mathfrak M}| .
$$

## Remarks

The source states: "Let $\mathcal M$ be a finite structure and let Half, R, J be unary predicates. We say that $\mathcal M$ is *(Half, R, J)-separated* whenever it satisfies the following conditions: (a) exactly half of the domain elements from $\mathcal M$ satisfy Half (b) the satisfaction of R implies the satisfaction of Half (c) the satisfaction of J implies the non-satisfaction of Half." and "such a property can be expressed in $\mathrm{FO}^2_{gl\%}$ with the following formula $\varphi_{\mathrm{eq}}(\mathrm{Half}, \mathrm{R}, \mathrm{J})$: [...] $\varphi_{\mathrm{eq}}(\mathrm{Half}, \mathrm{R}, \mathrm{J}) := \exists^{=50\%} x\, (\mathrm{Half}(x) \wedge \neg\mathrm{R}(x)) \vee \mathrm{J}(x)$" and "**Fact 1.** *For (Half, R, J)-separated $\mathcal M$ we have $\mathcal M \models \varphi_{eq}(\mathit{Half}, R, J)$ iff $|R(x)|_{\mathcal M} = |J(x)|_{\mathcal M}$.*" (p. 36:6). The page reads the scope of $\exists^{=50\%} x$ as the whole disjunction, as the source's picture and its proof do ("we conclude that $n = (n - |R(x)|_{\mathcal A}) + |J(x)|_{\mathcal A}$", full version, Appendix B.1, p. 16).

## Depends on

- [Two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md)
- [Global percentage quantifiers](../global-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.1, Fact 1, p. 36:6.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.1, the proof of Fact 1, p. 16.
