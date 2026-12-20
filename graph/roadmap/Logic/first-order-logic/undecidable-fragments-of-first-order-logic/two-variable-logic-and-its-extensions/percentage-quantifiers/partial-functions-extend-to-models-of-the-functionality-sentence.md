# In a structure with at least two elements, every partial function extends to a model of the functionality sentence

If a finite structure has at least two elements and its relation $F$ is a partial function, then the relations $R$ and $H$ can be interpreted so that the structure satisfies the functionality sentence $\varphi_{\mathrm{func}}$.

Let $\mathfrak M$ be a structure with a finite universe $M$ over a signature containing the binary relation symbol $F$ but not $R$ or $H$, such that $F^{\mathfrak M}$ is functional: for all $a, b, c \in M$, if $(a, b) \in F^{\mathfrak M}$ and $(a, c) \in F^{\mathfrak M}$, then $b = c$. If $|M| \ge 2$, then there are relations $R^{\mathfrak M}, H^{\mathfrak M} \subseteq M \times M$ such that the expansion of $\mathfrak M$ by them satisfies [the functionality sentence](functionality-sentence.md) $\varphi_{\mathrm{func}}$.

The page assumes that $M$ has at least two elements.

## Remarks

The statement is Lemma 17 of the full version, an unrefereed preprint (Appendix B.7, p. 18), restricted to structures with at least two elements; the published proof sketch of Theorem 9 announces the lemma (p. 36:9). Lemma 17 is printed for every finite structure with a functional $F^{\mathcal M}$. Its proof chooses, for each element $a$, sets $R_a$ and $H_a$: if $(a, b) \in F^{\mathcal M}$ for some $b \neq a$, then $R_a = \{(a, b), (a, a)\}$ and $H_a = \{(a, a)\}$; if $(a, a) \in F^{\mathcal M}$, the same sets for an arbitrary element $b \neq a$; and if $a$ has no $F$-successor, $R_a = H_a = \varnothing$. Then $R^{\mathcal M}$ is the union of the sets $R_a$ and $H^{\mathcal M}$ that of the sets $H_a$, and the proof calls the check of $\varphi_{func}$ easy (Appendix B.7, p. 18). The page adds the assumption $|M| \ge 2$, which the choice of an element $b \neq a$ in the second case uses.

## Depends on

- [The functionality sentence](functionality-sentence.md)
- [Local percentage quantifiers](local-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.2, the proof sketch of Theorem 9, p. 36:9.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.7, Lemma 17 and its proof, p. 18.
