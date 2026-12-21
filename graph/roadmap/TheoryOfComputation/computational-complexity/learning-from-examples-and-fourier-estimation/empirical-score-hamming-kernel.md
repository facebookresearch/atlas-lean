# Hamming-distance kernel for empirical low-degree prediction

Estimate all Fourier
coefficients through degree $d$ from the same labeled examples and evaluate their truncated
expansion at a query. Its score is the average label weighted by $\sum_{j=0}^d K_j(h)$,
where $h$ is that example's Hamming distance from the query and $K_j$ is the binary
Krawtchouk polynomial for the input dimension. Thus the two scores give the same sign vote.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.41(b), p. 90, asks for a distance-weighted vote for the shared-sample low-degree learner and a simplification of its weight. The Krawtchouk kernel and the pre-sign score identity for arbitrary real labels and fixed samples are proved here.
