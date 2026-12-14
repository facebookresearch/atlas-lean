# The halves sentence of a layer holds exactly when its two predicates split the universe into halves

For an entry with three variables of an input of SHTP, the sentence $\varphi^i_{\mathrm{halves}}$ holds in a finite structure exactly when $\mathit{FHalf}^{[i]}$ holds of exactly half of the elements and $\mathit{SHalf}^{[i]}$ of the other half.

Let $\varepsilon$ be an input of SHTP with an entry $\varepsilon_i$ of the form $u_i + v_i = w_i$ or $u_i \cdot v_i = w_i$, and let $\varphi^i_{\mathrm{halves}}$ be its sentence, as on [Well-prepared structures for an input of SHTP](well-prepared-structures.md). For every structure $\mathfrak M$ with a finite universe $M$ over a signature containing $\mathit{FHalf}^{[i]}$ and $\mathit{SHalf}^{[i]}$, $\mathfrak M \models \varphi^i_{\mathrm{halves}}$ if and only if

$$
|(\mathit{FHalf}^{[i]})^{\mathfrak M}| = \tfrac{1}{2}|M| \quad\text{and}\quad (\mathit{SHalf}^{[i]})^{\mathfrak M} = M \setminus (\mathit{FHalf}^{[i]})^{\mathfrak M} .
$$

## Remarks

The source states: "**Fact 3.** $\mathcal M \models \varphi^i_{halves}$ *holds iff exactly half of the domain elements from $\mathcal M$ are labelled with $\mathit{FHalf}^{[i]}$ and the other half of elements are labelled with $\mathit{SHalf}^{[i]}$.*" (p. 36:7), and proves it in the full version: "An immediate consequence of the semantics of $\mathrm{FO}^2_{gl\%}$." (Appendix B.2, p. 17). The page reads "the other half of elements are labelled with $\mathit{SHalf}^{[i]}$" as $\mathit{SHalf}^{[i]}$ holding exactly of the elements outside $\mathit{FHalf}^{[i]}$, which is what the first conjunct of $\varphi^i_{\mathrm{halves}}$ says.

## Depends on

- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)
- [Global percentage quantifiers](../global-percentage-quantifiers.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, Fact 3, p. 36:7.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.2, p. 17.
