# Optimal all-correct probability against an adaptive taster

For nonnegative normalized finite laws $p,q$, every strategy wins all $k$ rounds with probability
at most $M^k$. Here $M$ is one half of the sum, over ordered observations $(a,b)$, of the larger
of $p(a)q(b)$ and $q(a)p(b)$. A single strategy achieves the bound for every initial history
and every horizon: guess the order that assigns more mass to the current observation.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 8.4, p. 149, <https://theory.cs.princeton.edu/complexity/book.pdf>. The repeated hidden-order protocol is from the source; the exact optimum for general noisy observations and its proof are local.
