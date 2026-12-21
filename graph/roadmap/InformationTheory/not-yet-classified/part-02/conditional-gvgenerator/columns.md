# Greedy generator by conditional bad-word counts

Work over a finite field of size $q$
with decidable equality. For each nonzero message of length $k$, track a starting weight $w$.
With $r$ columns left, score a prefix by the sum, over those messages, of the numbers of
length-$r$ field words whose weight added to the tracked weight is below $d$. Select a column
minimizing the next score and update each tracked weight according to whether the message's
dot product with that column is nonzero. This gives a generator with $k$ rows, one column
per step; the choice of minimizer resolves ties.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §4.5, Algorithm 4.5.1 and Exercise 4.8(1)–(4), pp. 89–90. The algorithm minimizes the expected number of bad nonzero messages as columns are fixed. Here a minimizer is selected using unnormalized suffix counts from the accumulated weights, with an explicit continuation from each prefix.
