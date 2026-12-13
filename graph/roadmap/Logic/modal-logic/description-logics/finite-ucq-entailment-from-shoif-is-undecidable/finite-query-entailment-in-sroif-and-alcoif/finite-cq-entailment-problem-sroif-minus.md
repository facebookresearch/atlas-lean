# The finite CQ entailment problem for SROIF⁻ knowledge bases

With the concept names, role names, individual names and variables of the [finite UCQ entailment problem for SHOIF](../finite-ucq-entailment-problem.md), the page assumes that the pairs $(\mathcal K, q)$ of a finite [SROIF⁻ knowledge base](sroif-minus-knowledge-bases.md) $\mathcal K$ and a finite [conjunctive query](../conjunctive-queries.md) $q$ are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes such a pair and, if it does, the pair.

The *finite CQ entailment problem* for SROIF⁻ is the set of codes of the pairs $(\mathcal K, q)$ such that $\mathcal K$ [finitely entails](../finite-entailment.md) $q$.

## Remarks

The source fixes no sets of names and no coding of instances, and requires neither knowledge bases nor conjunctive queries to be finite: "A $\mathcal{SHOIF}$ knowledge base is a set of $\mathcal{SHOIF}$ axioms." (p. 249), "A conjunctive query (CQ) is a non-empty set of atoms." (p. 249), and "The description logic $\mathcal{SROIF}^-$ is obtained from $\mathcal{SHOIF}$ by allowing so called complex role inclusion axioms" (p. 253). The page adds the finiteness of knowledge bases and conjunctive queries and the coding.

## Depends on

- [The finite UCQ entailment problem for SHOIF knowledge bases](../finite-ucq-entailment-problem.md)
- [SROIF⁻ knowledge bases](sroif-minus-knowledge-bases.md)
- [Conjunctive queries and their matches in SHOIF interpretations](../conjunctive-queries.md)
- [Finite entailment of conjunctive queries and of unions of conjunctive queries](../finite-entailment.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the preliminaries, p. 249, and the section "Finite CQ Entailment in SROIF⁻", p. 253.
