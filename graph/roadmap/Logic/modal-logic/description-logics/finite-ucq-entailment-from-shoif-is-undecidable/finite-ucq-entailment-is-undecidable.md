# Finite entailment of unions of conjunctive queries from SHOIF knowledge bases is undecidable

With the names and the coding of the [finite UCQ entailment problem for SHOIF](finite-ucq-entailment-problem.md), the set of codes of the pairs $(\mathcal K, Q)$ of a finite [SHOIF knowledge base](shoif-knowledge-bases.md) $\mathcal K$ and a [union](unions-of-conjunctive-queries.md) $Q$ of finite [conjunctive queries](conjunctive-queries.md) such that $\mathcal K$ [finitely entails](finite-entailment.md) $Q$ is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "Corollary 11. Finite entailment of unions of conjunctive queries from $\mathcal{SHOIF}$ knowledge bases is undecidable." (p. 252), directly after Theorem 10, with no separate proof; its reduction starts from "Theorem 5 (Post, 1946). The Post Correspondence Problem is undecidable." (p. 250). The page states the corollary with the names and the coding that the [finite UCQ entailment problem for SHOIF](finite-ucq-entailment-problem.md) adds.

## Depends on

- [The finite UCQ entailment problem for SHOIF knowledge bases](finite-ucq-entailment-problem.md)
- [SHOIF axioms and knowledge bases](shoif-knowledge-bases.md)
- [Conjunctive queries and their matches in SHOIF interpretations](conjunctive-queries.md)
- [Unions of conjunctive queries](unions-of-conjunctive-queries.md)
- [Finite entailment of conjunctive queries and of unions of conjunctive queries](finite-entailment.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem over two letters with nonempty words is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/pcp-with-nonempty-words-over-two-letters-is-undecidable.md)
- [A Post correspondence instance has a solution if and only if its SHOIF knowledge base does not finitely entail its two queries](pcp-reduces-to-finite-ucq-non-entailment.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Decidability by multi-stack machines is closed under complement](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/not.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: Theorem 5, p. 250, and Theorem 10 and Corollary 11, p. 252.
