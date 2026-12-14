# Monadic dependence implies flip-breakability

If a class $\mathcal C$ of simple undirected graphs is monadically dependent, then it is flip-breakable. In particular the bound on the number of parts for a given radius is uniform over all graphs in the class and all target subset sizes.

## Proof idea

If prepatterns of unbounded order occur on insulators of fixed height and bounded cost, they yield arbitrarily large flipped crossings of bounded length or comparability grids as **induced subgraphs**. These patterns allow a first-order transduction to produce all graphs. Thus monadic dependence rules out the prepatterns. In their absence an insulator can be grown around vertices of the prescribed set. Two blocks of its columns then give large sets that a bounded flip separates. None of this requires the induced subgraphs themselves to belong to $\mathcal C$.

## Remarks

For finite input graphs the construction is algorithmic. For fixed $\mathcal C$ and $r$, it finds a $k_r$-flip and two subsets of the input set $W$ at distance greater than $r$, each of size at least $f_r(|W|)$ for an unbounded function $f_r:\mathbb N\to\mathbb N$. With adjacency-matrix input the running time is $O_{\mathcal C,r}(|V(G)|^2)$.

## Depends on

- [Monadic dependence of a graph class](../monadically-stable-and-monadically-dependent-classes.md)
- [Flip-breakability at every radius](flip-breakability.md)

## Proof depends on

- [First-order transductions of graph classes](../first-order-transduction-of-graph-classes.md)

## Expansion

State the induced-pattern extraction and the transductions from the three flipped crossing families and the comparability grids (Propositions 12.21–12.22). Then give the insulator construction for prepattern-free classes (Proposition 7.10) and the separation of two column blocks in a bounded flip (Proposition 8.1). These are the four steps from (i) to (v) in Theorem 13.1.

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739); [full version](https://arxiv.org/abs/2403.15201v2), Sections 2 and 4, Theorem 1.3 and Theorems 13.1–13.2.
