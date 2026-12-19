# Specifying the empty-tape machine model

Kuusisto and Reiter start their reduction with a deterministic machine with one head on a single right-infinite tape. The head starts on the first cell, all cells are blank, and the question concerns reaching a designated halting state. Each transition from a nonhalting state specifies a new state, a symbol to write, and a left or right move.

To define the halting predicate on machine descriptions, specify what a left move from the first cell does. The expansion must also identify how the path simulation represents that boundary step. A transition table with a left or right direction alone does not give the successor head position in this case.

## Depends on

None.

## Proof depends on

None.

## Sources

- A. Kuusisto and F. Reiter, [“Emptiness Problems for Distributed Automata”](https://doi.org/10.4204/EPTCS.256.15), GandALF 2017, §5, proof sketch of Theorem 5, pp. 216–217 (machine, initial configuration and local simulation).
