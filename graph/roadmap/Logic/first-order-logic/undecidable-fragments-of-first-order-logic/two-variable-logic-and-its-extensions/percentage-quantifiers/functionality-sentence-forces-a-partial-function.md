# The functionality sentence forces its relation F to be a partial function

In every finite structure that satisfies the functionality sentence $\varphi_{\mathrm{func}}$, the relation $F$ is a partial function: each element has at most one $F$-successor.

Let $\mathfrak M$ be a structure with a finite universe $M$ over a signature containing the binary relation symbols $F$, $R$ and $H$, and let $\varphi_{\mathrm{func}}$ be [the functionality sentence](functionality-sentence.md). If $\mathfrak M \models \varphi_{\mathrm{func}}$, then $F^{\mathfrak M}$ is functional: for all $a, b, c \in M$, if $(a, b) \in F^{\mathfrak M}$ and $(a, c) \in F^{\mathfrak M}$, then $b = c$.

## Remarks

The statement is Lemma 16 of the full version, an unrefereed preprint (Appendix B.7, p. 18), which the published proof sketch of Theorem 9 announces (p. 36:9). The proof counts $R$-successors: the two percentage conjuncts give $(H(x, y) \wedge x \neq y) \vee F(x, y)$ and $H(x, y)$ the same number of them; the third conjunct makes the witnesses of $F(x, y)$ disjoint from those of $H(x, y) \wedge x \neq y$, so the number of witnesses of $F(x, y)$ is the count for $H(x, y)$ minus the count for $H(x, y) \wedge x \neq y$, which is $1$ when $H(x, x)$ and $R(x, x)$ both hold and $0$ otherwise; hence every $x$ has at most one $R$-successor $y$ with $F(x, y)$, and since the first conjunct gives $F^{\mathcal M} \subseteq R^{\mathcal M}$, $F$ is functional (Appendix B.7, p. 18).

## Depends on

- [The functionality sentence](functionality-sentence.md)
- [Local percentage quantifiers](local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.2, the proof sketch of Theorem 9, p. 36:9.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.7, Lemma 16 and its proof, p. 18.
