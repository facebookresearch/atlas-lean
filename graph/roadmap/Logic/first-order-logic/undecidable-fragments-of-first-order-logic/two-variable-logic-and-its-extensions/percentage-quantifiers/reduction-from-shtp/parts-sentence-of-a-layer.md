# The parts sentence of a layer holds exactly when the variables' predicates lie in the prescribed halves

For an entry $u_i + v_i = w_i$ or $u_i \cdot v_i = w_i$ of an input of SHTP, the sentence $\varphi^i_{\mathrm{parts}}(u_i, v_i, w_i)$ holds exactly when every element satisfying $A_{u_i}$ or $A_{v_i}$ satisfies $\mathit{FHalf}^{[i]}$ and every element satisfying $A_{w_i}$ satisfies $\mathit{SHalf}^{[i]}$.

Let $\varepsilon$ be an input of SHTP with an entry $\varepsilon_i$ of the form $u_i + v_i = w_i$ or $u_i \cdot v_i = w_i$, and let $\varphi^i_{\mathrm{parts}}(u_i, v_i, w_i)$ be its sentence, as on [Well-prepared structures for an input of SHTP](well-prepared-structures.md). For every structure $\mathfrak M$ with a finite universe $M$ over a signature containing $A_{u_i}$, $A_{v_i}$, $A_{w_i}$, $\mathit{FHalf}^{[i]}$ and $\mathit{SHalf}^{[i]}$, $\mathfrak M \models \varphi^i_{\mathrm{parts}}(u_i, v_i, w_i)$ if and only if

$$
A_{u_i}^{\mathfrak M} \cup A_{v_i}^{\mathfrak M} \subseteq (\mathit{FHalf}^{[i]})^{\mathfrak M} \quad\text{and}\quad A_{w_i}^{\mathfrak M} \subseteq (\mathit{SHalf}^{[i]})^{\mathfrak M} .
$$

## Remarks

The source states: "**Fact 4.** $\mathcal M \models \varphi^i_{parti}(u_i, v_i, w_i)$ *holds iff for all elements $a \in M$, if $a$ satisfies $A_{u_i}(x) \vee A_{v_i}(x)$ then $a$ also satisfies $\mathit{FHalf}^{[i]}(x)$ and if $a$ satisfies $A_{w_i}(x)$ then $a$ also satisfies $\mathit{SHalf}^{[i]}(x)$.*" (p. 36:7), and proves it in the full version: "An immediate consequence of the semantics of $\mathrm{FO}^2_{gl\%}$." (Appendix B.2, p. 17).

## Depends on

- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, Fact 4, p. 36:7.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.2, p. 17.
