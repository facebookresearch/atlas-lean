# Exact k-Nim has nimber equal to its longest play when n is less than twice k

For $1\le k\le n<2k$, start with any vector $x$ of $n$ labelled nonnegative heap sizes. Each
player on turn reduces exactly $k$ positive heaps by freely chosen positive amounts, not
necessarily equal. The player unable to move loses. The game from $x$ is equivalent to a Nim
heap whose size is the maximum number of legal moves achievable from $x$: its Sprague–Grundy
value is that maximum, including zero for a terminal board. Equivalence compares outcomes
after adding any impartial game, not only the outcome of $x$ in isolation.

## Sources

- Endre Boros, Vladimir Gurvich, Nhan Bao Ho, Kazuhisa Makino and Peter Mursic, [arXiv:1508.04484v2](https://arxiv.org/abs/1508.04484v2), 17 January 2017, Theorem 1, p. 3, and §2, pp. 4–5.
