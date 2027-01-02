# Quiescence of all finite configurations and Culik–Yu Class One membership are undecidable

For one-dimensional cellular automata it is undecidable whether all finite configurations of a given automaton evolve to the quiescent configuration, including the version requiring linear-time convergence, and undecidable whether a given automaton is in Culik–Yu Class One.

The terms are those of the [Culik–Yu classes](culik-yu-classes-of-cellular-automata.md): a cellular automaton is given by its finite state set, finite neighborhood, local rule table and distinguished quiescent state. A segment is a finite consecutive block of nonquiescent cells surrounded by quiescent cells (Section 2 of the source).

**Theorem (Culik and Yu).**

1. (Theorem 5) It is undecidable whether all finite configurations of a given cellular automaton evolve to the quiescent configuration. The version requiring linear-time convergence is also undecidable: the automata of the source's reduction either have all finite configurations reaching quiescence within a number of steps linear in their initial segment lengths, or have a finite configuration that never reaches quiescence (proof, pp. 183–184).
2. (Corollary 1) It is undecidable whether a given cellular automaton is in Class One; the source obtains it from Theorem 5 by considering the stable state to be the quiescent state.

In the proof of Theorem 5 the source assigns to each Turing machine $M$ a cellular automaton $A$ such that $M$ accepts the empty language if and only if all finite configurations of $A$ evolve to the quiescent configuration: when the language accepted by $M$ is empty they evolve to it in linear time, and when it is not empty the segments that encode legal accepting sequences of instantaneous descriptions of $M$ never evolve to it. The Turing machines there have a single one-way infinite tape and a single read-write head.

## Depends on

- [Culik–Yu classes of cellular automata](culik-yu-classes-of-cellular-automata.md)
- [Cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md)
- [Finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness is undecidable](../../../computability/undecidable-properties-of-programs/emptiness-and-equivalence-problems-for-programs/not-tm2-decidable-empty.md)

## Sources

- Karel Culik II and Sheng Yu, "Undecidability of CA classification schemes", *Complex Systems* 2(2), pp. 177–190, 1988; read in the open-access copy published by the journal ([PDF](https://wpmedia.wolfram.com/sites/13/2018/02/02-2-2.pdf)): Section 2 (finite configurations, quiescent configuration, evolution), Definition 1 (Section 3), Theorem 5 and its proof (pp. 182–184) and Corollary 1 (p. 184).
