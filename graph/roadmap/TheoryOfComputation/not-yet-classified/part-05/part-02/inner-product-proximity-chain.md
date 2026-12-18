# A linear-size three-probe proximity proof for binary inner product

The input consists of two binary strings of the same positive length $n$. A valid input
has inner product one modulo two. The proof supplies $n$ product bits and $n+1$ prefix bits.
Choose one of $2n+2$ checks uniformly: check a coordinate product, one prefix update, or
one of the two endpoint values. Every check reads at most three bits. Every valid input
has a proof passing all checks. For every input and proof, there is a valid input differing
in at most twice the number of failed checks, counting the two strings separately. Thus
rejection is at least one quarter of relative distance, normalized by the $2n$ input bits.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Example 7.15, p. 180, gives a partial-sum proof for ordinary parity. Exercise 7.17(a), p. 197, asks for a three-query linear-length proximity system for inner product with a positive constant rejection rate. The particular product/prefix proof, check probabilities and bounds are proved here.
