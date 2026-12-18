# Mutual independence of the cardinality sentences over Janiczak's theory

Let $\mathsf{Jan}$ be [Janiczak's theory of an equivalence relation](janiczak-s-theory-of-an-equivalence-relation.md), with cardinality sentences $(\mathsf{A}_n)_{n \in \mathbb{N}}$. The sentences $\mathsf{A}_n$ are mutually independent over $\mathsf{Jan}$: for every subset $S \subseteq \mathbb{N}$, the theory

$$\mathsf{Jan} + \{\mathsf{A}_n \mid n \in S\} + \{\neg \mathsf{A}_n \mid n \in \mathbb{N} \setminus S\}$$

is [consistent](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md). Equivalently, for every pair of disjoint finite subsets $F, G \subseteq \mathbb{N}$, the theory $\mathsf{Jan} + \{\mathsf{A}_n \mid n \in F\} + \{\neg \mathsf{A}_n \mid n \in G\}$ is consistent (including the degenerate case $F = G = \varnothing$, which states the consistency of $\mathsf{Jan}$).

## Depends on

- [Janiczak's theory of an equivalence relation](janiczak-s-theory-of-an-equivalence-relation.md)
- [Consistent set of formulas](../../../../../first-order-logic/g-del-s-completeness-theorem/consistent.md)

## Proof depends on

None.

## Sources

- A. Visser, "Essential hereditary undecidability", *Archive for Mathematical Logic* 63(5–6):529–562, 2024, <https://doi.org/10.1007/s00153-024-00911-y>; read in the publisher's open-access PDF, with its page numbers: Section 2.3, p. 537 (immediately before Theorem 7).
