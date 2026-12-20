# Trace with early timeout

Each successful request records its range size and zero-based
answer. A final `none` denotes a timed-out request, with the earlier successful prefix intact.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 2.2, p. 41, asks about decision algorithms. The stronger trace observation and explicit timeout convention are defined here.
