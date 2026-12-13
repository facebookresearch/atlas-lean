# Emptiness of a delay-block automaton in linear time

Given a finite automaton with delay blocks $A$ presented by its locations and transitions, one can decide in linear time whether its timed output language $L(A)$ is empty.

## Proof idea

The source observes that $L(A)$ is nonempty exactly when an accepting location is reachable from the start in the underlying directed graph. The search follows every kind of transition, regardless of its label or delay. If the start is accepting, the length-zero path already generates the empty word: a language containing that word is not empty.

## Depends on

- [Timed output language of a delay-block automaton](timed-output-language.md)

## Proof depends on

- [Breadth-first search lists exactly the reachable vertices](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/breadth-first-search/order-mem-iff-reachable.md)
- [Linear cost bound for breadth-first search on adjacency lists](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/breadth-first-search/bfs-with-parents-time-le.md)

## Sources

- K. Chatterjee, T. A. Henzinger and V. S. Prabhu, [*Finite automata with time-delay blocks*](https://doi.org/10.1145/2380356.2380370), EMSOFT 2012; [extended version](https://arxiv.org/abs/1207.7019v4), §5.1, Proposition 12 and its proof.
