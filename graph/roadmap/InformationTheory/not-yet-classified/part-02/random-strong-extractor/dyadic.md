# Calibrated binary input, seed and output lengths

For $k\le n$, target error $2^{-b}$ and $m+2b\le k$, take
$d=2b+\lceil\log_2(n-k+2)\rceil$ seed bits. A single table on $2^n$ inputs and $2^d$
seeds strongly extracts $m$ output bits for all sources of cap $2^{-k}$. Here natural
subtraction is clipped, and $n-k$ is the ordinary difference under the hypothesis. The
additive two keeps the seed formula defined when $n=k$.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §6.2.1, Theorem 6.17, p. 179; The source gives m=k−2log₂(1/ε)−O(1) and d=log₂(n−k)+2log₂(1/ε)+O(1); here ε=2⁻ᵇ, m≤k−2b and d=2b+⌈log₂(n−k+2)⌉.
