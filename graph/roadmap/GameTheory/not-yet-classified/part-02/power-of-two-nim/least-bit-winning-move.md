# Removing the least set-bit weight gives a winning move

For any finite list of natural heaps and a common cap in the naturals extended by infinity,
suppose the position is not losing for the next player in global power-of-two Nim. Some legal
one-heap removal leaves the opponent a losing position with new cap equal to the weight of
the least set bit of the old xor. The new cap is exactly the amount taken, applies to every
heap, and is finite even when the opening cap was infinite.

## Sources

- Larsson and Rubinstein-Salzedo, [arXiv:1509.08527v1](https://arxiv.org/abs/1509.08527v1), 28 September 2015, §8, proof of Theorem 22, p. 12.
