# Parity has a small DNF of majorities

For every input length $n$, the function that is $1$ exactly on the $n$-bit strings of odd Hamming weight can be computed by a polynomial-size disjunctive normal form of majority gates. A majority test accepts when at least half of its inputs are $1$; inputs may include constants. The tests are made in parallel, and the outer formula is an OR of ANDs of their outputs or their negations.

## Depends on

- [DNF formulas](../../../lower-bounds-for-ac0-circuits/dnf.md)
- [Parity on bitstrings](../../../../complexity-classes/time-and-space-complexity-classes/parity-dec.md)
- [Hamming weight](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/hamming-weight.md)

## Proof depends on

Elementary threshold tests on the number of ones.

## Sources

- Igor C. Oliveira, Rahul Santhanam and Srikanth Srinivasan, [*Parity Helps to Compute Majority*](https://doi.org/10.4230/LIPIcs.CCC.2019.23), CCC 2019, §1, p. 23:2 (small DNF of majorities).
