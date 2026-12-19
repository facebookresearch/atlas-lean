# A class of fields that uniformly interprets all nonempty graphs has a hereditarily undecidable theory

A theory is *hereditarily undecidable* if every theory in the same language contained in it is not [decidable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Here a class $\mathcal K_0$ of $\mathcal L_0$-structures is *uniformly interpretable* in a class $\mathcal K_1$ of $\mathcal L_1$-structures if there are an $\mathcal L_1$-formula $\delta(x_1, \ldots, x_n)$ and, for each atomic $\mathcal L_0$-formula $\varphi(y_1, \ldots, y_m)$, an $\mathcal L_1$-formula $\varphi'(\bar x_1, \ldots, \bar x_m)$ in disjoint $n$-tuples of variables, such that every $B \in \mathcal K_0$ has some $A \in \mathcal K_1$ and a surjection $f : \delta(A^n) \to B$ with $B \models \varphi(f(\bar a_1), \ldots, f(\bar a_m))$ exactly when $A \models \varphi'(\bar a_1, \ldots, \bar a_m)$, for all atomic $\varphi$ and all $\bar a_i \in \delta(A^n)$; it is *uniformly interpretable with parameters* if this holds after expanding $\mathcal L_1$ by finitely many constant symbols (Tyrrell, 2024, Definitions 2.1 and 2.2). A *graph* is a set with a symmetric irreflexive binary relation. If the class of nonempty graphs is uniformly interpretable with parameters in a class $\mathcal K$ of [fields](../../../../Algebra/rings-and-fields/field.md), then the common theory of the fields in $\mathcal K$ in the language of rings is hereditarily undecidable.

## Depends on

- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Hereditary undecidability passes along uniform interpretations with parameters](ershov-transfer-of-hereditary-undecidability.md)
- [The theory of graphs is hereditarily undecidable](../theories-of-finite-structures/theory-of-graphs-is-hereditarily-undecidable.md)

## Expansion


## Sources

- B. Tyrrell, "Finite undecidability in PAC and PRC fields", *Annals of Pure and Applied Logic* 175(10):103465, 2024, doi:10.1016/j.apal.2024.103465; read as arXiv:2212.12918v2, <https://arxiv.org/abs/2212.12918v2>: Corollary 2.8 and its proof.
