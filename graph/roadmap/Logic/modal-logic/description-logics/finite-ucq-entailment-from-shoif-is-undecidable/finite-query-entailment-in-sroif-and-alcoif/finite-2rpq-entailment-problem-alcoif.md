# The finite 2RPQ entailment problem for ALCOIF knowledge bases

With the concept names, role names, individual names and variables of the [finite UCQ entailment problem for SHOIF](../finite-ucq-entailment-problem.md), the page assumes that the pairs $(\mathcal K, \varphi)$ of a finite [ALCOIF knowledge base](alcoif-knowledge-bases.md) $\mathcal K$ and a [two-way regular path query](two-way-regular-path-queries.md) $\varphi$ are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes such a pair and, if it does, the pair.

The *finite 2RPQ entailment problem* for ALCOIF is the set of codes of the pairs $(\mathcal K, \varphi)$ such that $\mathcal K$ [finitely entails](two-way-regular-path-queries.md) $\varphi$.

## Remarks

The source fixes no sets of names and no coding of instances, and does not require knowledge bases to be finite: "A $\mathcal{SHOIF}$ knowledge base is a set of $\mathcal{SHOIF}$ axioms." (p. 249) and "Furthermore, we recall that an $\mathcal{ALCOIF}$ knowledge base is a $\mathcal{SHOIF}$ knowledge base that does not have role inclusions nor transitivity axioms." (p. 253). The page adds the finiteness of knowledge bases and the coding.

## Depends on

- [The finite UCQ entailment problem for SHOIF knowledge bases](../finite-ucq-entailment-problem.md)
- [ALCOIF knowledge bases](alcoif-knowledge-bases.md)
- [Two-way regular path queries](two-way-regular-path-queries.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the preliminaries, p. 249, and the section "Finite 2RPQ Entailment from ALCOIF KBs", p. 253.
