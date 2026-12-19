# Flip-breakability and monadic dependence

A graph class is monadically dependent exactly when it is flip-breakable. The criterion applies to all classes of simple undirected graphs, not only those closed under induced subgraphs.

## Idea

Changing adjacency uniformly between a few vertex parts can undo dense connections. Flip-breakability asks whether, after such a change, two large pieces of a prescribed vertex set can be put beyond a prescribed distance from each other. The distance is measured in the whole changed graph: a short path through vertices outside the prescribed set would still join the pieces. There is no restriction on distances within either piece.

## Statements

- [The flip-breakability characterization](characterization.md)
- [Flips on a bounded vertex partition](k-flips.md)
- [Flip-breakability at every radius](flip-breakability.md)
- [Passing to induced subgraphs](hereditary-closure.md)
- [Recovering adjacency from a colored flip](recovering-adjacency.md)
- [Monadic dependence implies flip-breakability](dependence-implies-breakability.md)
- [Shattering a vertex set by a formula](monadic-shattering.md)
- [Flip-breakable vertex sets](flip-breakable-vertex-sets.md)
- [Monadic dependence through bounded monadic shattering](monadic-dependence-via-bounded-shattering.md)
- [A bounded colouring decides a formula on distant pairs](gaifman-colouring-of-distant-pairs.md)
- [Large flip-breakable sets are not monadically shattered](flip-breakable-sets-are-not-shattered.md)
- [Flip-breakability implies monadic dependence](flip-breakable-classes-are-monadically-dependent.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, *Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*, [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560. The [full version](https://arxiv.org/abs/2403.15201v2) gives Definition 1.2, Theorem 1.3 and the proof in Section 13.
