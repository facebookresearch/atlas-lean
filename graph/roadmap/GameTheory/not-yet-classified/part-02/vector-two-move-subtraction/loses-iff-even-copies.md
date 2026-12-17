# Winner test using two quotient parities

For two nonzero moves and a position $x$ in $\mathbb N^d$ of arbitrary finite dimension,
first remove the largest whole multiple of their sum that fits in $x$. From the remaining
vector compute, separately for each move, the largest number of whole copies that fit. The
player on turn loses exactly when both counts are even. A count may be zero; coordinates of
a move may be zero. This decides the outcome without enumerating a game tree.

## Sources

- Larsson, Saha and Yokoo, [*Finite subtraction games in more than one dimension*](https://arxiv.org/html/2307.12458v1), arXiv:2307.12458v1, 23 July 2023, §5, Algorithm 1 and Corollary 22; the explicit parity test is verified here, without a bit-complexity claim.
