# The finite UCQ entailment problem for SHOIF knowledge bases

The page assumes that the concept names are $A_0, A_1, \dots$, the simple role names $s_0, s_1, \dots$, the non-simple role names $n_0, n_1, \dots$, the individual names $a_0, a_1, \dots$ and the variables $x_0, x_1, \dots$, pairwise distinct and one of each for each natural number: $N_C = \{A_0, A_1, \dots\}$, $\mathbf{R_s} = \{s_0, s_1, \dots\}$, $\mathbf{R_n} = \{n_0, n_1, \dots\}$ and $N_I = \{a_0, a_1, \dots\}$ in the signature of [SHOIF](shoif-concepts.md), and $N_V = \{x_0, x_1, \dots\}$ in [conjunctive queries](conjunctive-queries.md). It also assumes that the pairs $(\mathcal K, Q)$ of a finite [SHOIF knowledge base](shoif-knowledge-bases.md) $\mathcal K$ and a [union of conjunctive queries](unions-of-conjunctive-queries.md) $Q$ whose conjunctive queries are finite are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes such a pair and, if it does, the pair.

The *finite UCQ entailment problem* for SHOIF is the set of codes of the pairs $(\mathcal K, Q)$ such that $\mathcal K$ [finitely entails](finite-entailment.md) $Q$.

## Remarks

The source fixes no sets of names and no coding of instances, and requires neither knowledge bases nor conjunctive queries to be finite: "A $\mathcal{SHOIF}$ knowledge base is a set of $\mathcal{SHOIF}$ axioms." (p. 249) and "A conjunctive query (CQ) is a non-empty set of atoms." (p. 249). It states its entailment problem as "The query entailment problem is defined as follows: given a knowledge base $\mathcal K$ and a query $q$, decide whether $\mathcal K \models q$." (p. 249). The page adds the finiteness of knowledge bases and conjunctive queries, the names and the coding.

## Depends on

- [SHOIF roles and concepts](shoif-concepts.md)
- [SHOIF axioms and knowledge bases](shoif-knowledge-bases.md)
- [Conjunctive queries and their matches in SHOIF interpretations](conjunctive-queries.md)
- [Unions of conjunctive queries](unions-of-conjunctive-queries.md)
- [Finite entailment of conjunctive queries and of unions of conjunctive queries](finite-entailment.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the sections "The Description Logic SHOIF" and "(Unions of) Conjunctive Queries" and Definition 1, p. 249.
