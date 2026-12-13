# Two-way regular path queries

A *two-way regular path expression* (2RPE) is a regular expression over the alphabet $\mathbf R$ of [SHOIF roles](../shoif-concepts.md), the role names and their inverses; a word $r_1 \cdots r_n$ of roles, possibly empty, *matches* a 2RPE $\mathit{exp}$ when it lies in the [language of $\mathit{exp}$](../../../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md). For a [SHOIF interpretation](../shoif-interpretations.md) $\mathcal I$, the 2RPE $\mathit{exp}$ denotes the relation $\mathit{exp}^{\mathcal I}$ of the pairs $(\delta, \delta') \in \Delta^{\mathcal I} \times \Delta^{\mathcal I}$ for which there are a word $r_1 \cdots r_n$ matching $\mathit{exp}$ and elements $\delta_0, \dots, \delta_n$ of $\Delta^{\mathcal I}$ with $\delta_0 = \delta$, $\delta_n = \delta'$ and $(\delta_{i-1}, \delta_i) \in r_i^{\mathcal I}$ for $1 \leq i \leq n$.

A *two-way regular path query* (2RPQ) is an atom $\mathit{exp}(t, t')$ of a 2RPE $\mathit{exp}$ and [terms](../conjunctive-queries.md) $t$ and $t'$. For a SHOIF interpretation $\mathcal I$, an *evaluation* is a total function $\pi$ from $\{t, t'\}$ to $\Delta^{\mathcal I}$ with $\pi(a) = a^{\mathcal I}$ for each individual name $a$ among $t$ and $t'$, and $\mathcal I \models^{\pi} \mathit{exp}(t, t')$ when $(\pi(t), \pi(t')) \in \mathit{exp}^{\mathcal I}$. The interpretation $\mathcal I$ *satisfies* $\mathit{exp}(t, t')$ when $\mathcal I \models^{\pi} \mathit{exp}(t, t')$ for some evaluation $\pi$, and a [SHOIF knowledge base](../shoif-knowledge-bases.md) $\mathcal K$ *finitely entails* $\mathit{exp}(t, t')$, written $\mathcal K \models_{\mathrm{fin}} \mathit{exp}(t, t')$, when every [model](../models-of-shoif-knowledge-bases.md) of $\mathcal K$ with a finite domain satisfies $\mathit{exp}(t, t')$.

## Remarks

Definition 14 of the source reads: "A two-way regular path expression (2RPE) is a regular expression over the alphabet $\mathbf R$ consisting of role names and their inverses. Given an interpretation $\mathcal I$, the semantics of a 2RPE $\mathit{exp}$ is a binary relation such that $\mathit{exp}^{\mathcal I}$ contains all pairs $(\delta, \delta') \in \Delta^{\mathcal I} \times \Delta^{\mathcal I}$ for which there is a word $r_1 \ldots r_n$ of roles matching $\mathit{exp}$ such that there exist domain elements $\delta_0 \ldots \delta_n$ with $\delta_0 = \delta$ and $\delta_n = \delta'$ and $(\delta_{i-1}, \delta_i) \in r_i^{\mathcal I}$ for $1 \leq i \leq n$. A 2-way regular path query (2RPQ) is one atom $\mathit{exp}(t, t')$ where $\mathit{exp}$ is a 2RPE and $t, t'$ are terms. Evaluation, satisfaction and entailment for 2RPQs are then defined in the same way as for conjunctive queries." (p. 253). The page spells out evaluation, satisfaction and finite entailment for 2RPQs as the source defines them for [conjunctive queries](../conjunctive-queries.md) (p. 249) and [Definition 1](../finite-entailment.md) (p. 249), and adds that the matching word may be empty.

## Depends on

- [SHOIF roles and concepts](../shoif-concepts.md)
- [Language denoted by a regular expression](../../../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/is-regex-denoted.md)
- [Interpretations of SHOIF roles and concepts](../shoif-interpretations.md)
- [Conjunctive queries and their matches in SHOIF interpretations](../conjunctive-queries.md)
- [SHOIF axioms and knowledge bases](../shoif-knowledge-bases.md)
- [Models of SHOIF knowledge bases](../models-of-shoif-knowledge-bases.md)

## Sources

- S. Rudolph, "Undecidability results for database-inspired reasoning problems in very expressive description logics", in C. Baral, J. P. Delgrande and F. Wolter (eds.), *Proceedings, Fifteenth International Conference on Principles of Knowledge Representation and Reasoning (KR 2016)*, AAAI Press, 2016, pp. 247–256; read in the [proceedings PDF in the AAAI digital library](https://cdn.aaai.org/ocs/12787/12787-57550-1-PB.pdf), whose page numbers are used: the section "(Unions of) Conjunctive Queries" and Definition 1, p. 249, and Definition 14, p. 253.
