# Materialized advice and preprocessing query count

Run the first oracle procedure
once; for every candidate and basis vector run its local predictor on all $n$ tapes, taking
a majority (ties give zero). Store $L$ length-$m$ vectors. The same $n$ tapes can be reused for
every candidate and basis position: only independence within an amplified vote is required.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, Problem 7.12(3), p. 276, asks for a deterministic second stage. The actual first-stage preprocessing, reuse of independent tapes and call accounting are given here.
