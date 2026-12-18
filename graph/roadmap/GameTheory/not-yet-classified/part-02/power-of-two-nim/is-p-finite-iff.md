# Finite-cap outcome by the least nonzero bit of the nim-sum

Let the heaps be any finite list of natural sizes, possibly empty, and let the current shared
cap be a natural $r$. On each normal-play turn remove a positive amount from one heap, at most
the current cap. The amount removed is the next cap for every heap. A position loses for the
player to move exactly when $r$ is strictly smaller than the weight of the least set bit of
the heap xor. Zero xor has infinite least-bit weight, so loses at every finite cap. A zero cap
admits no move; equality with a finite least-bit weight permits a winning move.

## Sources

- Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1), 28 September 2015, §8, Theorem 22, p. 12.
