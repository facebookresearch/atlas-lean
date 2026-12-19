# In a well-prepared structure, the multiplication sentence forces the sizes to multiply

For an entry $u_i \cdot v_i = w_i$ of an input of SHTP, every well-prepared structure that satisfies the multiplication sentence $\varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$ has $|A_{u_i}| \cdot |A_{v_i}| = |A_{w_i}|$.

Let $\varepsilon$ be an input of SHTP with an entry $\varepsilon_i$ of the form $u_i \cdot v_i = w_i$, let $\varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$ be its sentence, as on [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md), and let $\mathfrak M$ be a structure with a finite universe that is [well-prepared](well-prepared-structures.md) for $\varepsilon$. If $\mathfrak M \models \varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$, then

$$
|A_{u_i}^{\mathfrak M}| \cdot |A_{v_i}^{\mathfrak M}| = |A_{w_i}^{\mathfrak M}| .
$$

## Remarks

The statement is Lemma 5 of the source (p. 36:8). The full version derives it from Lemma 4: by part (i), each element of $A_{u_i}$ is linked by $\mathrm{Mult}_i^{\mathcal M}$ to exactly $|A^{\mathcal M}_{v_i}|$ elements of $A_{w_i}$; by backward-functionality, part (ii), distinct elements of $A_{u_i}$ have disjoint sets of such successors, which gives $|A^{\mathcal M}_{w_i}| \ge |A^{\mathcal M}_{u_i}| \cdot |A^{\mathcal M}_{v_i}|$; and since, again by part (ii) as the proof says, every element of $A^{\mathcal M}_{w_i}$ is linked to some element of $A^{\mathcal M}_{u_i}$, the inequality is an equality (Appendix B.5, p. 17).

## Depends on

- [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md)
- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)

## Proof depends on

- [In a well-prepared structure, the count and backward-functionality sentences fix the multiplication relation's successors and predecessors](count-and-backward-functionality-sentences.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, Lemma 5, p. 36:8.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.5, p. 17.
