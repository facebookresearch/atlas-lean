# Exact range semantics

Evaluate a trace score by averaging freshly and uniformly at
each requested range, with no timeout. The test receives both the range-answer history and the
leaf output. An event is represented by its zero-one score.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 2.2, p. 41, starts with an adaptive algorithm using exact uniform draws; this recursion states the finite observation law of that algorithm.
