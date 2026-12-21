# Shared table lookup batch

Each row supplies a uniform seed index, an independent
uniform reference word and private test coins. Replace the index by its actual table entry
once before testing descriptions. One private string is reused for the two calls in a row;
the generated word, reference word and coins have independent marginal sources.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.10(1), pp. 274–275, gives a proposed generator truth table. This batch layout and sharing are choices of the verifier here.
