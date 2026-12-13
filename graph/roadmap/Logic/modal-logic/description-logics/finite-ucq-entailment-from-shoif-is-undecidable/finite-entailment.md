# Finite entailment of conjunctive queries and of unions of conjunctive queries

Let $\mathcal K$ be a [SHOIF knowledge base](shoif-knowledge-bases.md) or a [SROIF⁻ knowledge base](finite-query-entailment-in-sroif-and-alcoif/sroif-minus-knowledge-bases.md). Then $\mathcal K$ *finitely entails* a [conjunctive query](conjunctive-queries.md) $q$, written $\mathcal K \models_{\mathrm{fin}} q$, when every model $\mathcal I$ of $\mathcal K$ (a [model of a SHOIF knowledge base](models-of-shoif-knowledge-bases.md), or of a [SROIF⁻ knowledge base](finite-query-entailment-in-sroif-and-alcoif/sroif-minus-knowledge-bases.md)) whose domain $\Delta^{\mathcal I}$ is finite satisfies $q$. Likewise, $\mathcal K$ *finitely entails* a [union of conjunctive queries](unions-of-conjunctive-queries.md) $Q$, written $\mathcal K \models_{\mathrm{fin}} Q$, when every model of $\mathcal K$ with a finite domain satisfies $Q$.

## Remarks

Definition 1 of the source reads, in part: "Likewise we say $\mathcal K$ finitely entails a conjunctive query $q$ (or a union of conjunctive queries $Q$) and write $\mathcal K \models_{\mathrm{fin}} q$ ($\mathcal K \models_{\mathrm{fin}} Q$), if for every interpretation $\mathcal I = (\Delta^{\mathcal I}, \cdot^{\mathcal I})$ with $\mathcal I \models \mathcal K$ and finite $\Delta^{\mathcal I}$ holds $\mathcal I \models q$ ($\mathcal I \models Q$)." (p. 249). It is stated in the preliminaries on SHOIF, and the source applies it to a SROIF⁻ knowledge base in Theorem 12: "Then the answer to $\mathbb P$ is "yes" if and only if $\mathcal K'_{\mathbb P} \not\models_{\mathrm{fin}} \{\mathit{badcycle}(x, x)\}$." (p. 253).

## Depends on

- [SHOIF axioms and knowledge bases](shoif-knowledge-bases.md)
- [SROIF⁻ knowledge bases](finite-query-entailment-in-sroif-and-alcoif/sroif-minus-knowledge-bases.md)
- [Models of SHOIF knowledge bases](models-of-shoif-knowledge-bases.md)
- [Conjunctive queries and their matches in SHOIF interpretations](conjunctive-queries.md)
- [Unions of conjunctive queries](unions-of-conjunctive-queries.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Definition 1, p. 249, and Theorem 12, p. 253.
