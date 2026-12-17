# Seed assumptions for one group

On the given probability space the $t$ measurable seeds are pairwise independent. For
each individual seed, the evaluated signs on distinct keys are unbiased and four-wise
independent. These are different requirements: reusing one random hash in all cells is
not justified by its four-wise independence across keys.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3), p. 76; the seed assumptions needed for averaging, and the weaker pairwise requirement across cells, are explicit here.
