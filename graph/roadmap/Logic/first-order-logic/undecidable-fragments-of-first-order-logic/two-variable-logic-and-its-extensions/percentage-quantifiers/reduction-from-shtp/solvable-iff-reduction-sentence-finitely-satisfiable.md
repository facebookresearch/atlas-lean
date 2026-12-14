# An input of SHTP has a solution exactly when its reduction sentence has a finite model

For every input $\varepsilon$ of SHTP, the reduction sentence $\varphi^\varepsilon_{\mathrm{red}}$, a sentence of two-variable logic with global percentage quantifiers computable from $\varepsilon$, is finitely satisfiable if and only if $\varepsilon$ has a solution over $\mathbb N$.

Let $\mathbb N = \{0, 1, 2, \dots\}$. For every input $\varepsilon$ of [SHTP](../simpler-hilbert-s-tenth-problem.md), with the sentence $\varphi^\varepsilon_{\mathrm{red}}$ of [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md),

$$
\varepsilon \text{ has a solution over } \mathbb N \quad\text{if and only if}\quad \varphi^\varepsilon_{\mathrm{red}} \text{ is finitely satisfiable},
$$

where finitely satisfiable is meant as for [two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md). Moreover, a multi-stack machine computes the code of $\varphi^\varepsilon_{\mathrm{red}}$ from the code of $\varepsilon$.

The page assumes that inputs of SHTP are coded as on the SHTP page, that the sentences of $\mathrm{FO}^2_{\mathrm{gl}\%}$ over the signature with unary predicate symbols $P_0, P_1, \dots$ and binary predicate symbols $Q_0, Q_1, \dots$ are coded by natural numbers through a coding computable in both directions, and that the symbols $A_u$, $\mathit{FHalf}^{[i]}$, $\mathit{SHalf}^{[i]}$ and $\mathit{Mult}_i$ are chosen among these by a computable rule from $u$ and $i$.

## Remarks

The source states: "As the last piece in the proof we show that each solution of the system $\varepsilon$ corresponds to some model of $\varphi^\varepsilon_{\mathrm{red}}$. Its proof is routine and relies on the correctness of all previously announced facts (consult [7, Appendix B] for more details). Hence, by the undecidability of SHTP, we immediately conclude:" (p. 36:8). The full version states: "We need to show that $\varepsilon$ has a solution iff $\varphi^\varepsilon_{\mathrm{red}}$ is finitely satisfiable. For the “if” direction take any finite model $\mathcal M$ of $\varphi^\varepsilon_{\mathrm{red}}$ and let $S : \mathrm{Var}(\varepsilon)$ be a function that maps a variable $v$ to $|A^{\mathcal M}_v|$. From Lemma 5, Lemma 3, Fact 2 it is easy to conclude that $S$ is indeed the solution of $\varepsilon$." and, for the other direction, builds a structure with "a) $|M|$ is even and $\frac{|M|}{2} > max\{S(v) + S(u) : v, u \in \mathrm{Var}(\varepsilon)\}$ and $|M| > \sum_{i \in \mathrm{Var}(\varepsilon)} S(i)$" and checks "by routine case enumeration, that $\mathcal M \models \varphi^\varepsilon_{\mathrm{red}}$" (Appendix B.6, pp. 17–18). The source fixes no signature and no coding, and leaves the computability of $\varepsilon \mapsto \varphi^\varepsilon_{\mathrm{red}}$ implicit; the page adds them.

## Depends on

- [The simpler Hilbert's tenth problem SHTP](../simpler-hilbert-s-tenth-problem.md)
- [The reduction sentence of an input of SHTP](reduction-sentence-of-an-input-of-shtp.md)
- [Two-variable logic with global percentage quantifiers](../two-variable-logic-with-global-percentage-quantifiers.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The sentence for an entry u = 1 holds exactly when one element carries the variable's predicate](sentence-for-an-entry-u-equals-one.md)
- [The halves sentence of a layer holds exactly when its two predicates split the universe into halves](halves-sentence-of-a-layer.md)
- [The parts sentence of a layer holds exactly when the variables' predicates lie in the prescribed halves](parts-sentence-of-a-layer.md)
- [In a well-prepared structure, the addition sentence holds exactly when the sizes add up](addition-sentence-in-a-well-prepared-structure.md)
- [In a well-prepared structure, the count and backward-functionality sentences fix the multiplication relation's successors and predecessors](count-and-backward-functionality-sentences.md)
- [In a well-prepared structure, the multiplication sentence forces the sizes to multiply](multiplication-sentence-in-a-well-prepared-structure.md)

## Sources

- B. Bednarczyk, M. Orłowska, A. Pacanowska and T. Tan, "On Classical Decidable Logics Extended with Percentage Quantifiers and Arithmetics", in M. Bojańczyk and C. Chekuri (eds.), *41st IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2021)*, Leibniz International Proceedings in Informatics 213, Schloss Dagstuhl – Leibniz-Zentrum für Informatik, 2021, article 36, [doi:10.4230/LIPIcs.FSTTCS.2021.36](https://doi.org/10.4230/LIPIcs.FSTTCS.2021.36) (open access, CC BY 4.0); read in the published PDF, whose page numbers are used: Section 3.1.2, the paragraph before Theorem 6, p. 36:8.
- The full version of the same paper, arXiv:2106.15250v2 (3 October 2021), <https://arxiv.org/abs/2106.15250v2>, an unrefereed preprint, cited by PDF page: Appendix B.6, the proof of Theorem 6, pp. 17–18.
