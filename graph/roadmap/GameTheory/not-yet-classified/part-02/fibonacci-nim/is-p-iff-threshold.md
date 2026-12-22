# Losing positions in Fibonacci Nim

For every heap $n$ and current removal cap $r$, the
position is losing for the player about to move exactly when the heap is empty or the cap is
strictly below the least Zeckendorf summand of $n$. A removal of $k$ sets the opponent's cap to
$2k$, and normal play is used throughout.

## Sources

- U. Larsson and S. Rubinstein-Salzedo, [*Grundy values of Fibonacci nim*](https://arxiv.org/pdf/1410.0332v2), arXiv:1410.0332v2 (19 May 2015), Theorem 4.1, pp. 3–4, attributed there to Whinihan (1963). The explicit empty-heap disjunct implements the source's missing-summand convention.
