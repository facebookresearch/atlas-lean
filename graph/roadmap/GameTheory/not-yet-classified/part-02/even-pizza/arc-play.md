# Endpoint play on a circular arc

On an $n$-cycle, `ArcPlay s m xs` records a complete
legal order for consuming an arc of $m$ uneaten slices beginning at clockwise index $s$ (indices
wrap modulo $n$). Either endpoint can be taken, shortening the arc by one. In a pizza play the
arc has length at most $n-1$, since the opening slice has already been removed.

## Sources

- J. Cibulka, J. Kynčl, V. Mészáros, R. Stolař and P. Valtr, [*Solution of Peter Winkler's Pizza Problem*](https://arxiv.org/pdf/0812.4322v1), arXiv:0812.4322v1 (23 December 2008), p. 2, for the legal moves; the deque encoding is defined here.
