# Freeness for a finite forbidden family

Let $[k]=\{0,\ldots,k-1\}$, with $[0]=\varnothing$. A forbidden family $\mathcal F$ is a finite set of finite simple graphs: each member $F$ has its own order $k$ and vertex set $[k]$. Fix $n\in\mathbb N$ and a simple graph $G$ on $[n]$.

The host $G$ is **$\mathcal F$-free** if for every $F\in\mathcal F$ there is no injective map $f:V(F)\to[n]$ that sends every edge of $F$ to an edge of $G$. Only edges must be preserved: extra edges between vertices of the copy are allowed. This is subgraph exclusion, not induced-subgraph exclusion.

## Depends on

- [Simple Finite Graph](simple-finite-graph.md)
- [Contains Subgraph](contains-subgraph.md)

## Sources

- [Mathlib, a `Copy` is an injective graph homomorphism](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Copy.lean#L82-L86)
- [Ten Proofs, compactness specification: `FiniteGraph` and `FamilyFree`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/ComparatorChallenges/J_CompactnessConjecture.lean#L10-L16)
- The only source given for this statement is OpenAI's published material (the openai/ten-proofs repository at revision 94bc0feb), which we have not read; we have not checked the statement against a source.
