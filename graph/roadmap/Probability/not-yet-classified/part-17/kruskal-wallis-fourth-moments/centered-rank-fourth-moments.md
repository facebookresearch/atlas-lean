# The five fourth moments of centered ranks

Let `N ≥ 4` and let
`Y_i = σ i + 1 - (N + 1)/2` for a uniform permutation `σ` of the `N` positions. Write
`P2 = N * (N^2 - 1) / 12` and `P4 = N * (N^2 - 1) * (3 * N^2 - 7) / 240` for the
population sums of squares and fourth powers. The indices denoted by different letters are
pairwise distinct.

* `E[Y_i^4] = P4 / N`.
* `E[Y_i^3 * Y_j] = -P4 / (N * (N - 1))`.
* `E[Y_i^2 * Y_j^2] = (P2^2 - P4) / (N * (N - 1))`.
* `E[Y_i^2 * Y_j * Y_k] = (2 * P4 - P2^2) / (N * (N - 1) * (N - 2))`.
* `E[Y_i * Y_j * Y_k * Y_l] = (3 * P2^2 - 6 * P4) / (N * (N - 1) * (N - 2) * (N - 3))`.
