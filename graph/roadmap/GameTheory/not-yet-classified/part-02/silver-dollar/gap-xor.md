# Alternating gap xor

For a strictly decreasing list of distinct occupied cells, pair
consecutive entries starting on the right. Each pair $a>b$ contributes the number of empty
cells between its two coins, $a-b-1$. A leftover leftmost coin contributes its coordinate,
the number of cells before it. Combine the contributions by bitwise xor; the empty xor is zero.
On arbitrary lists natural subtraction truncates, so the pair term is $\max(a-b-1,0)$.

## Sources

- Graham Farr and Nhan Bao Ho, [arXiv:1702.07068v1](https://arxiv.org/abs/1702.07068v1), 23 February 2017, §1.3, p. 5, unnumbered two-case formula.
