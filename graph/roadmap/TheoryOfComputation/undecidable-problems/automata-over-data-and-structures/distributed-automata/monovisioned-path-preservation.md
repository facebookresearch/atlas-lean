# Preserving path acceptance with a monovisioned automaton

From any one-relation distributed automaton $A$ over a finite label alphabet, one can effectively construct a monovisioned distributed automaton $B$ over the same alphabet such that, for **each** labeled directed path pointed at its last vertex, $B$ accepts it if and only if $A$ does. Paths are finite and nonempty; acceptance means that the last vertex reaches an accepting state at some time, including time zero.

## Depends on

- [Distributed automata, paths and acceptance](distributed-automata.md)
- [Monovisioned distributed automata](monovisioned-automaton.md)

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §5, p. 217 (construction stated immediately before Lemma 6).
