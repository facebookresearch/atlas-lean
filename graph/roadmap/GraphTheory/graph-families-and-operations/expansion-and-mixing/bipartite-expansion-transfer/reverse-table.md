# Materialize a reverse table from forward port evaluations

Given a function $f$ on left ports and an enumeration, evaluate $f$ once per entry and store
its answer followed by the input. The second component counts forward evaluations, not time
or the cost of later searching the table. Duplicate inputs are not silently removed.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §4.5, Problem 4.1, p. 121, asks about explicit constructions. This preprocessing and its call count distinguish explicit listing from local inverse access.
