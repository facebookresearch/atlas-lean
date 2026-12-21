# The flip-breakability characterization

Let $\mathcal C$ be a class of simple undirected graphs. Then $\mathcal C$ is monadically dependent if and only if it is flip-breakable. Here monadic dependence means that no first-order transduction from $\mathcal C$ produces every finite simple undirected graph. The two implications below prove the equivalence.

## Remarks

A transduction in this statement colors the input vertices, defines the output adjacency by one fixed first-order formula on the colored graph, then takes an induced subgraph. The class $\mathcal C$ need not be hereditary.

The paper's separate hardness theorem **does** assume heredity: on a hereditary, monadically independent graph class, first-order model checking is $\mathrm{AW}[*]$-hard. The equivalence above is not a tractability theorem for model checking.

## Depends on

- [Flip-breakability at every radius](flip-breakability.md)
- [Monadic dependence of a graph class](../monadically-stable-and-monadically-dependent-classes.md)
- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Proof depends on

- [Uniform separation in monadically dependent graph classes](uniform-separation-in-dependent-classes.md)
- [Flip-breakability implies monadic dependence](breakability-implies-dependence.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739) (not read; unverified). In the full version, arXiv:2403.15201v2, see §19.1, Definitions 19.2–19.3, p. 106 for transductions and finite output graphs, Theorems 1.3 and 13.1 for the equivalence, and Conjecture 1.1 and Theorem 1.7 for the model-checking distinction (not read; unverified).
