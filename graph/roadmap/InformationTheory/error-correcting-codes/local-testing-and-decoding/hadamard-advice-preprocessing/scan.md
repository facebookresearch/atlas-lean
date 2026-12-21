# Deterministic readout loop

Scan the coordinates, accumulating one binary-field
multiply and one add per step. The second component counts just those field operations.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 7.12(3), p. 276, asks for $O(m)$ deterministic decoding. The linear scan below has neither a received-word oracle nor a random seed.
