# The common-word lower bound for finite automata

This node covers the lower-bound input in Barceló, Figueira and Libkin's proof of Theorem 6.7: given a list of finite automata over a common alphabet, is there a word accepted by every automaton? The number of automata is part of the input.

## Expansion

Expand the PSPACE-hardness reduction cited there to Kozen, keeping its constructed automata, the common-word acceptance condition and the size of the entire list explicit.

## Depends on

- [Encoded NFA](../encoded-finite-automata/encoded-nfa.md)
- [Polynomial space for decision problems](../../complexity-classes/time-and-space-complexity-classes/pspace.md)

## Proof depends on

None.

## Sources

- P. Barceló, D. Figueira and L. Libkin, [“Graph logics with rational relations”](https://doi.org/10.2168/LMCS-9(3:1)2013), *Logical Methods in Computer Science* 9(3:1), 2013, [full text](https://arxiv.org/abs/1304.4150v2), §6.2, proof of Theorem 6.7, first paragraph (nonemptiness of the intersection of the given NFAs and reference [26], D. Kozen, “Lower bounds for natural proof systems”, FOCS 1977).
