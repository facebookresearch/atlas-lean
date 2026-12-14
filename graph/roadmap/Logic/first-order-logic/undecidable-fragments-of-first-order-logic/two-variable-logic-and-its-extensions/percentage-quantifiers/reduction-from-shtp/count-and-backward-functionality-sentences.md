# In a well-prepared structure, the count and backward-functionality sentences fix the multiplication relation's successors and predecessors

For an entry $u_i \cdot v_i = w_i$ of an input of SHTP and a well-prepared structure satisfying the link sentence, the count sentence holds exactly when every element of $A_{u_i}$ has $|A_{v_i}|$ successors in $A_{w_i}$ under $\mathit{Mult}_i$, and the backward-functionality sentence holds exactly when every element has at most one $\mathit{Mult}_i$-predecessor.

Let $\varepsilon$ be an input of SHTP with an entry $\varepsilon_i$ of the form $u_i \cdot v_i = w_i$, let $\varphi^i_{\mathrm{link}}(u_i, w_i)$, $\varphi^i_{\mathrm{count}}(u_i, v_i, w_i)$ and $\varphi^i_{\mathrm{bfunc}}(u_i, v_i, w_i)$ be its sentences, as on [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md), and let $\mathfrak M$ be a structure with a finite universe $M$ that is [well-prepared](well-prepared-structures.md) for $\varepsilon$ and satisfies $\varphi^i_{\mathrm{link}}(u_i, w_i)$. Then:

1. $\mathfrak M \models \varphi^i_{\mathrm{count}}(u_i, v_i, w_i)$ if and only if every $a \in A_{u_i}^{\mathfrak M}$ is related by $\mathit{Mult}_i^{\mathfrak M}$ to exactly $|A_{v_i}^{\mathfrak M}|$ elements of $A_{w_i}^{\mathfrak M}$, that is, $|\{b \in A_{w_i}^{\mathfrak M} : (a, b) \in \mathit{Mult}_i^{\mathfrak M}\}| = |A_{v_i}^{\mathfrak M}|$;
2. $\mathfrak M \models \varphi^i_{\mathrm{bfunc}}(u_i, v_i, w_i)$ if and only if $\mathit{Mult}_i^{\mathfrak M}$ is backward-functional: for every $b \in M$ there is at most one $a \in M$ with $(a, b) \in \mathit{Mult}_i^{\mathfrak M}$.

## Remarks

The source states: "**Lemma 4.** *Let $\mathcal M$ be a well-prepared structure satisfying $\varphi^i_{link}(u_i, w_i)$. We have that (i) $\mathcal M$ satisfies $\varphi^i_{count}(u_i, v_i, w_i)$ iff every $a \in M$ satisfying $A_{u_i}$ is connected via $\mathit{Mult}_i$ to exactly $|A_{v_i}|$ elements satisfying $A_{w_i}$ and (ii) $\mathcal M$ satisfies $\varphi^i_{bfunc}(u_i, v_i, w_i)$ iff the binary relation $\mathit{Mult}_i^{\mathcal M}$ linking elements satisfying $A_{u_i}(x)$ with those satisfying $A_{w_i}(x)$ is backward-functional.*" (p. 36:8), after "A careful reader can notice that they are actually instances of $\varphi_{\mathrm{eq}}(\mathrm{Half}, \mathrm{R}, \mathrm{J})$ formula from Section 3.1.1. In the case of $\varphi^i_{\mathrm{count}}(u_i, v_i, w_i)$ we have $\mathrm{Half} = \mathrm{SHalf}^{[i]}$, $\mathrm{J} = A_{v_i}$ and the $\mathrm{Mult}_i$-successors of $x$ play the role of elements labelled by R. For the last formula one can see that we remove exactly one element from $\mathrm{SHalf}^{[i]}$ ($y$ that is equal to $x$) and we replace it with the $\mathrm{Mult}_i$-predecessors of $x$, which implies that there is the unique such predecessor." (p. 36:8). The full version proves it: "Observe $\varphi^i_{\mathrm{count}}(u_i, v_i, w_i)$ that is actually an instance of $\varphi_{\mathrm{eq}}(\mathrm{Half}, \mathrm{R}, \mathrm{J})$ formula from Section 3.1.1 with $\mathrm{Half} = \mathrm{SHalf}^{[i]}$, $\mathrm{J} = A_{v_i}$ and the $\mathrm{Mult}_i$-successors of $x$ play the role of elements labelled by R. For $\varphi^i_{\mathrm{bfunc}}(u_i, v_i, w_i)$ we proceed similarly." (Appendix B.4, p. 17). The source does not define backward-functional; the page reads it as every element having at most one $\mathit{Mult}_i$-predecessor, after "each element labelled with $A^{\mathcal M}_w$ has exactly one predecessor from $A^{\mathcal M}_u$ and hence the relation $\mathrm{Mult}^{\mathcal M}$ is backward-functional." (p. 36:7).

## Depends on

- [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md)
- [Well-prepared structures for an input of SHTP](well-prepared-structures.md)

## Proof depends on

- [In a structure split into halves, a percentage quantifier expresses that two sets in different halves have the same size](equicardinality-from-a-percentage-quantifier.md)
- [The halves sentence of a layer holds exactly when its two predicates split the universe into halves](halves-sentence-of-a-layer.md)
- [The parts sentence of a layer holds exactly when the variables' predicates lie in the prescribed halves](parts-sentence-of-a-layer.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, pp. 36:7–36:8, Lemma 4.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.4, p. 17.
