# In a well-prepared structure, the addition sentence holds exactly when the sizes add up

For an entry $u_i + v_i = w_i$ of an input of SHTP, a well-prepared structure satisfies the addition sentence $\varphi^i_{\mathrm{add}}(u_i, v_i, w_i)$ exactly when $|A_{u_i}| + |A_{v_i}| = |A_{w_i}|$.

Let $\varepsilon$ be an input of SHTP with an entry $\varepsilon_i$ of the form $u_i + v_i = w_i$, let $\varphi^i_{\mathrm{add}}(u_i, v_i, w_i)$ be its sentence, as on [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md), and let $\mathfrak M$ be a structure with a finite universe that is [well-prepared](well-prepared-structures.md) for $\varepsilon$. Then

$$
\mathfrak M \models \varphi^i_{\mathrm{add}}(u_i, v_i, w_i) \quad\text{if and only if}\quad |A_{u_i}^{\mathfrak M}| + |A_{v_i}^{\mathfrak M}| = |A_{w_i}^{\mathfrak M}| .
$$

## Remarks

The source states: "**Lemma 3.** *A well-prepared $\mathcal M$ satisfies $\varphi^i_{add}(u_i, v_i, w_i)$ iff $|A_{u_i}(x)|_{\mathcal M} + |A_{v_i}(x)|_{\mathcal M} = |A_{w_i}(x)|_{\mathcal M}$.*" (p. 36:7), after "Note that the above formula is exactly the $\varphi_{\mathrm{eq}}(\mathrm{Half}, \mathrm{R}, \mathrm{J})$ formula from Section 3.1.1, with $\mathrm{Half} = \mathrm{FHalf}^{[i]}(x)$, $\mathrm{J} = A_{w_i}$ and R defined as a union of $A_{u_i}$ and $A_{v_i}$." (p. 36:7) and "Knowing that exactly 50% of domain elements of an intended model satisfy $\mathrm{FHalf}^{[i]}$ and that $A_{u_i}$, $A_{v_i}$ and $A_{w_i}$ label disjoint parts of the model" (p. 36:7). The full version proves it: "Identical to the proof Fact 1, by taking $\mathrm{Half} = \mathrm{FHalf}^{[i]}(x)$, $\mathrm{J} = A_{w_i}$ and R defined as the union of $A_{u_i}$ and $A_{v_i}$." (Appendix B.3, p. 17).

## Depends on

- [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md)
- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)

## Proof depends on

- [In a structure split into halves, a percentage quantifier expresses that two sets in different halves have the same size](equicardinality-from-a-percentage-quantifier.md)
- [The halves sentence of a layer holds exactly when its two predicates split the universe into halves](halves-sentence-of-a-layer.md)
- [The parts sentence of a layer holds exactly when the variables' predicates lie in the prescribed halves](parts-sentence-of-a-layer.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, Lemma 3 and the paragraph before it, p. 36:7.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.3, p. 17.
