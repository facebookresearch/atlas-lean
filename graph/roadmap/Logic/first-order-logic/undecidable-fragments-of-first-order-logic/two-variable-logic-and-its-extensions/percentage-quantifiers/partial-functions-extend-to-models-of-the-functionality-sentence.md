# In a structure with at least two elements, every partial function extends to a model of the functionality sentence

If a finite structure has at least two elements and its relation $F$ is a partial function, then the relations $R$ and $H$ can be interpreted so that the structure satisfies the functionality sentence $\varphi_{\mathrm{func}}$.

Let $\mathfrak M$ be a structure with a finite universe $M$ over a signature containing the binary relation symbol $F$ but not $R$ or $H$, such that $F^{\mathfrak M}$ is functional: for all $a, b, c \in M$, if $(a, b) \in F^{\mathfrak M}$ and $(a, c) \in F^{\mathfrak M}$, then $b = c$. If $|M| \ge 2$, then there are relations $R^{\mathfrak M}, H^{\mathfrak M} \subseteq M \times M$ such that the expansion of $\mathfrak M$ by them satisfies [the functionality sentence](functionality-sentence.md) $\varphi_{\mathrm{func}}$.

The page assumes that $M$ has at least two elements.

## Remarks

The source states, in its proof sketch of Theorem 9: "In the appendix we will show that [...] every structure $\mathcal M$ with functional $F$ can be extended by $H$ and $R$, such that $\varphi_{func}$ holds." (p. 36:9), and in the full version: "**Lemma 17.** *Every finite $\mathcal M$ with a functional $F^{\mathcal M}$ can be extended by interpretation of $R, H$ in a way that $\mathcal M \models \varphi_{func}$.*" with the proof "Take any such $\mathcal M$ and for all element $a \in M$ we define $R_a$ and $H_a$ as follows. If there is $b \neq a$ such that $(a, b) \in F^{\mathcal M}$ we put $R_a = \{(a, b), (a, a)\}$ and $H_a = \{(a, a)\}$. If $(a, a) \in F^{\mathcal M}$ holds then we take any $b \neq a$ and put define $R_a, H_a$ as above. If there is no $b$ such that $(a, b) \in F^{\mathcal M}$ we keep $R_a$ and $H_a$ empty. Now put $R^{\mathcal M} = \bigcup_{a \in M} R_a$ and $H^{\mathcal M} = \bigcup_{a \in M} H_a$. It is easy to verify that such an extended $\mathcal M$ satisfies $\varphi_{func}$." (Appendix B.7, p. 18). The page adds the assumption $|M| \ge 2$, which the proof's step "we take any $b \neq a$" uses.

## Depends on

- [The functionality sentence](functionality-sentence.md)
- [Local percentage quantifiers](local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.2, the proof sketch of Theorem 9, p. 36:9.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.7, Lemma 17 and its proof, p. 18.
