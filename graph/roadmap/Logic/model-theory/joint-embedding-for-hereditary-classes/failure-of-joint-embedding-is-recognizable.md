# Failure of joint embedding is recognizable for finitely many forbidden induced subgraphs

There is an algorithm that, given finitely many finite graphs, halts exactly when the class of finite graphs avoiding them as induced subgraphs fails the joint embedding property.

**Theorem.** Code each finite set $\mathcal F$ of finite simple graphs by a natural number. The predicate of $\mathcal F$ that holds when $\mathrm{Forb}(\mathcal F)$ does not have the [joint embedding property](joint-embedding-property.md) is [recognizable](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md). Here $\mathrm{Forb}(\mathcal F)$ is the class of finite simple graphs with no induced subgraph isomorphic to a member of $\mathcal F$, and embeddings are isomorphisms onto induced subgraphs.

Equivalently, the joint embedding property of $\mathrm{Forb}(\mathcal F)$ is a co-recognizable predicate of $\mathcal F$.

## Depends on

- [Joint embedding property](joint-embedding-property.md)
- [Recognizability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)
- [Existential projection preserves recursive enumerability](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/exists.md)

## Expansion

A good expansion links:

- a page for the bound: if $A$ and $B$ embed into a common graph in $\mathrm{Forb}(\mathcal F)$, they embed into one with at most $|A| + |B|$ vertices;
- a page for the coding of finite simple graphs, with membership in $\mathrm{Forb}(\mathcal F)$ and the bounded search for a common extension as computable predicates.

It also compares the statement with Section 2 of the source.

## Sources

- S. Braunfeld, "The undecidability of joint embedding and joint homomorphism for hereditary graph classes", *Discrete Mathematics & Theoretical Computer Science* 21(2), Permutation Patterns 2018, 2019, paper 9, <https://doi.org/10.23638/DMTCS-21-2-9>, Section 2 in the numbering of arXiv:1903.11932v4 (not read; unverified), for hereditary graph classes given by forbidden induced subgraphs.

The main result is derived here.
