# In a well-prepared structure, the multiplication sentence forces the sizes to multiply

For an entry $u_i \cdot v_i = w_i$ of an input of SHTP, every well-prepared structure that satisfies the multiplication sentence $\varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$ has $|A_{u_i}| \cdot |A_{v_i}| = |A_{w_i}|$.

Let $\varepsilon$ be an input of SHTP with an entry $\varepsilon_i$ of the form $u_i \cdot v_i = w_i$, let $\varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$ be its sentence, as on [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md), and let $\mathfrak M$ be a structure with a finite universe that is [well-prepared](well-prepared-structures.md) for $\varepsilon$. If $\mathfrak M \models \varphi^i_{\mathrm{mult}}(u_i, v_i, w_i)$, then

$$
|A_{u_i}^{\mathfrak M}| \cdot |A_{v_i}^{\mathfrak M}| = |A_{w_i}^{\mathfrak M}| .
$$

## Remarks

The source states: "**Lemma 5.** *If a well-prepared $\mathcal M$ satisfies $\varphi^i_{mult}(u_i, v_i, w_i)$, then $|A_{u_i}(x)|_{\mathcal M} \cdot |A_{v_i}(x)|_{\mathcal M} = |A_{w_i}(x)|_{\mathcal M}$.*" (p. 36:8). The full version proves it: "Then from Lemma 4(i) it follows that every domain element labelled by $A_{u_i}$ is connected via $\mathrm{Mult}_i^{\mathcal M}$ relation with exactly $|A^{\mathcal M}_{v_i}|$ that satisfies $A_{w_i}$. By backward-functionality of $\mathrm{Mult}_i^{\mathcal M}$ (guaranteed by Lemma 4(ii)) the sets of elements labelled with $A_{w_i}$ and connected to elements satisfying $A_{u_i}$ are disjoint. Hence, by combining such facts, we infer that $|A^{\mathcal M}_{w_i}| \ge |A^{\mathcal M}_{u_i}| \cdot |A^{\mathcal M}_{v_i}|$. But by Lemma 4(ii) we also know that every element from $A^{\mathcal M}_{w_i}$ is connected via $\mathrm{Mult}_i^{\mathcal M}$ to some element from $A^{\mathcal M}_{u_i}$. Hence the mentioned inequality becomes the equality." (Appendix B.5, p. 17).

## Depends on

- [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md)
- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)

## Proof depends on

- [In a well-prepared structure, the count and backward-functionality sentences fix the multiplication relation's successors and predecessors](count-and-backward-functionality-sentences.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, Lemma 5, p. 36:8.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.5, p. 17.
