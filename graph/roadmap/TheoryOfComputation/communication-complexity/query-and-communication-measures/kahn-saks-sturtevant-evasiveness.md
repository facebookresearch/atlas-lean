# Kahn–Saks–Sturtevant: monotone graph properties are evasive on prime-power vertex counts

Kahn, Saks and Sturtevant used fixed-point theorems from topology to prove that every nontrivial monotone graph property on a prime-power number of vertices requires querying all edges.

**Theorem (Kahn–Saks–Sturtevant, 1984).** A graph property on vertex set $[n]$ is a set $\mathcal{P}$ of graphs closed under isomorphism; it is monotone if it is closed under adding edges, and nontrivial if it contains some but not all graphs on $[n]$. If $n$ is a prime power, then every nontrivial monotone graph property on $[n]$ is evasive: every deterministic decision tree that decides $\mathcal{P}$ by querying adjacency bits makes $\binom{n}{2}$ queries on some input.

## Expansion

A non-evasive monotone property determines a simplicial complex (the graphs not in $\mathcal{P}$, viewed as edge sets) that is collapsible, hence $\mathbb{Z}_p$-acyclic. The symmetric group acts on the complex, and a transitive subgroup of the form $\mathbb{F}_q \rtimes \mathbb{F}_q^\times$ acting on $[q]$ with $q = n$ a prime power has a normal $p$-subgroup with cyclic quotient. By Oliver's theorem, when a group with a normal $p$-subgroup and cyclic quotient acts on a $\mathbb{Z}_p$-acyclic complex, its fixed-point set is $\mathbb{Z}_p$-acyclic and in particular nonempty, so some nonempty face, an edge set of a graph outside $\mathcal{P}$, is invariant. The group acts transitively on the edges of the complete graph, so an invariant nonempty edge set contains every edge; hence the complete graph is outside $\mathcal{P}$, contradicting monotonicity and nontriviality.

Key unstated prerequisites needed before this node is ready for formalization:

- Collapsible simplicial complexes associated with non-evasive monotone Boolean functions.
- Oliver's fixed-point theorem for groups with a normal $p$-subgroup and cyclic quotient acting on $\mathbb{Z}_p$-acyclic complexes.

## Depends on

- [Decision-tree depth and degree of a Boolean function](decision-tree-depth-and-degree-of-a-boolean.md)

## Proof depends on

- [Decision-tree depth and degree of a Boolean function](decision-tree-depth-and-degree-of-a-boolean.md)

## Sources

- J. Kahn, M. Saks and D. Sturtevant, "A topological approach to evasiveness", Combinatorica 4(4) (1984), 297–306, [doi:10.1007/BF02579140](https://doi.org/10.1007/BF02579140) (main theorem, stated in the abstract and Section 1).
