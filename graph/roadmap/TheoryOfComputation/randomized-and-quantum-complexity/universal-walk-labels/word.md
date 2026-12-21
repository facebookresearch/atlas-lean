# Consecutive walks encoded by blocks

For $k$ blocks of $t$ labels each, flatten the
array in chronological order into one word. The next block starts at the preceding endpoint;
the path is not reset between blocks.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.2, Example 3.8, p. 54; amplifies by lengthening the walk; the block flattening defined here resumes each block at the preceding endpoint.
