# Undecidability of emptiness on pointed graphs

There is no algorithm that, given the finite description of a distributed automaton, decides whether it accepts some finite pointed directed graph. The graph is nonempty, with labels from the automaton's finite alphabet and one edge relation for each relation of the automaton. Acceptance asks whether the distinguished vertex ever visits an accepting state, not whether all vertices accept.

## Proof sketch

To pass from paths to arbitrary graphs, Kuusisto and Reiter construct a monovisioned automaton with the same behavior on paths. The new automaton accepts some pointed graph exactly when it accepts some pointed path. Thus a general emptiness test, even one for monovisioned automata alone, would decide the directed-path problem.

## Depends on

- [Distributed automata, pointed graphs and acceptance](distributed-automata.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of emptiness on directed paths](directed-path-emptiness-undecidable.md)
- [Preserving path acceptance with a monovisioned automaton](monovisioned-path-preservation.md)
- [A nonempty monovisioned language contains a pointed path](monovisioned-path-witness.md)
- [Decidability transfers along mapping reductions](../../../computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §1, p. 211, and §5, pp. 217–218 (reduction following Theorem 5 and Lemmas 6–7).
