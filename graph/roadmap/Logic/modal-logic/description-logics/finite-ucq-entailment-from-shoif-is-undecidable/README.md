# Finite query entailment in SHOIF, SROIF⁻ and ALCOIF

A knowledge base finitely entails a query when the query holds in every model of the knowledge base with a finite domain. For the description logic SHOIF, with nominals, inverse roles, functionality axioms, role inclusions and transitivity axioms, the finite entailment problem for unions of conjunctive queries is undecidable (Rudolph). So are the finite entailment problem for conjunctive queries over SROIF⁻ knowledge bases, which add complex role inclusion axioms, and the finite entailment problem for two-way regular path queries over ALCOIF knowledge bases, which have no role inclusions and no transitivity axioms. Each proof reduces the Post correspondence problem: the finite models of a knowledge base built from an instance that satisfy none of the queries are chains that spell one word both as a concatenation of the instance's first words and as a concatenation of its second words, with a role that matches the boundaries of the two concatenations one to one; the queries detect cycles of the chain and crossings of that role.

Finite and unrestricted entailment differ: the SHOIF knowledge base with the axioms $\top \sqsubseteq \exists r.\top$, $r \sqsubseteq r'$ and $\mathrm{Trans}(r')$ does not entail the conjunctive query $\{r'(x, x)\}$, but finitely entails it.

- [SHOIF roles and concepts](shoif-concepts.md)
- [SHOIF axioms and knowledge bases](shoif-knowledge-bases.md)
- [Interpretations of SHOIF roles and concepts](shoif-interpretations.md)
- [Models of SHOIF knowledge bases](models-of-shoif-knowledge-bases.md)
- [Conjunctive queries and their matches in SHOIF interpretations](conjunctive-queries.md)
- [Unions of conjunctive queries](unions-of-conjunctive-queries.md)
- [Finite entailment of conjunctive queries and of unions of conjunctive queries](finite-entailment.md)
- [The finite UCQ entailment problem for SHOIF knowledge bases](finite-ucq-entailment-problem.md)
- [The SHOIF knowledge base and the two queries of a Post correspondence instance](pcp-knowledge-base.md)
- [Solution models of a Post correspondence instance](solution-models.md)
- [Every solution model extends to a model of the SHOIF knowledge base that satisfies neither query](solution-models-extend-to-counter-models.md)
- [Every finite model of the SHOIF knowledge base that satisfies neither query is isomorphic to a solution model](finite-counter-models-are-solution-models.md)
- [A Post correspondence instance has a solution if and only if its SHOIF knowledge base does not finitely entail its two queries](pcp-reduces-to-finite-ucq-non-entailment.md)
- [The finite UCQ entailment problem for SHOIF knowledge bases is undecidable](finite-ucq-entailment-is-undecidable.md)
- [Finite query entailment in SROIF⁻ and ALCOIF](finite-query-entailment-in-sroif-and-alcoif/README.md)

## Sources

S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the preliminaries, pp. 248–250 (Definition 1 and Example 2 on p. 249, the knowledge base $\mathcal K_2$ and Definition 3 on p. 250), the reduction for SHOIF, pp. 250–252 (Definition 6, Axioms (1)–(22), Lemmas 7 and 8, Theorem 10 and Corollary 11), and the related results, p. 253 (Theorems 12 and 15 and Corollaries 13 and 16).

S. Rudolph, "The curse of finiteness: undecidability of database-inspired reasoning problems in very expressive description logics", in *Proceedings of the 29th International Workshop on Description Logics (DL 2016)*, CEUR Workshop Proceedings 1577, 2016, paper 12, a shortened version of the KR 2016 paper; read in the [CEUR copy](https://ceur-ws.org/Vol-1577/paper_12.pdf): Theorem 2 and Corollaries 1–3.
