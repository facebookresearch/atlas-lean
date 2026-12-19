# A nonempty monovisioned language contains a pointed path

Let $A$ be a monovisioned distributed automaton over a finite alphabet with one edge relation. It has a rejecting sink: a vertex enters that state if it sees two different incoming states or sees the sink, and cannot leave it. Then $A$ accepts some finite pointed labeled graph if and only if it accepts a finite labeled directed path pointed at its last vertex. In both cases the distinguished vertex must visit an accepting state at some time. A single vertex is allowed as a path.

## Proof sketch

Kuusisto and Reiter first take an accepted tree. Up to the rounds that can influence the root's first acceptance, siblings must agree in state: a disagreement would send their parent to the rejecting sink and propagate toward the root. This is the path-witness step. The converse needs no transformation, since a pointed path is a pointed graph.

## Depends on

- [Distributed automata, paths and acceptance](distributed-automata.md)
- [Monovisioned distributed automata](monovisioned-automaton.md)

## Proof depends on

- [A nonempty distributed-automaton language contains a pointed tree](pointed-tree-witness.md)

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §5, Lemma 7 and its proof, p. 218.
