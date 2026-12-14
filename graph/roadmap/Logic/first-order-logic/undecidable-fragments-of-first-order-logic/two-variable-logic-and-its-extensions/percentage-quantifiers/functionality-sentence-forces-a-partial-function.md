# The functionality sentence forces its relation F to be a partial function

In every finite structure that satisfies the functionality sentence $\varphi_{\mathrm{func}}$, the relation $F$ is a partial function: each element has at most one $F$-successor.

Let $\mathfrak M$ be a structure with a finite universe $M$ over a signature containing the binary relation symbols $F$, $R$ and $H$, and let $\varphi_{\mathrm{func}}$ be [the functionality sentence](functionality-sentence.md). If $\mathfrak M \models \varphi_{\mathrm{func}}$, then $F^{\mathfrak M}$ is functional: for all $a, b, c \in M$, if $(a, b) \in F^{\mathfrak M}$ and $(a, c) \in F^{\mathfrak M}$, then $b = c$.

## Remarks

The source states, in its proof sketch of Theorem 9: "In the appendix we will show that if $\mathcal M \models \varphi_{func}$ then $F$ is indeed functional" (p. 36:9), and in the full version: "**Lemma 16.** *For all models $\mathcal M$ of $\varphi_{func}$ we have that $F^{\mathcal M}$ is functional.*" with the proof "From (c) and (e) we have $|((H(x, y) \wedge x \neq y) \vee F(x, y)|_{R,y} = |H(x, y)|_{R,y}$. [...] We can see that $|H(x, y)|_{R,y} - |H(x, y) \wedge x \neq y|_{R,y}$ is equal 1 if both $H(x, x)$ and $R(x, x)$ and 0 otherwise. Hence, we conclude that for all $x$ the number of $R$-successors $y$ of $x$ satisfying $F(x, y)$ is either zero or one. By (b) we know that $F^{\mathcal M}$ is a subset of $R^{\mathcal M}$ thus $F$ is indeed functional." (Appendix B.7, p. 18).

## Depends on

- [The functionality sentence](functionality-sentence.md)
- [Local percentage quantifiers](local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.2, the proof sketch of Theorem 9, p. 36:9.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.7, Lemma 16 and its proof, p. 18.
