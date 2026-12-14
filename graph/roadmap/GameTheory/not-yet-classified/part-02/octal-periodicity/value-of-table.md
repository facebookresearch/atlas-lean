# Checking a finite table of strip values

For an octal game whose digits allow
removing at most $k$ counters, consider a proposed value for each strip shorter than $N$.
At each length, check that no legal pair of smaller strips has exclusive-or equal to the
proposed value, and that every smaller nonnegative integer is obtained by such a pair. If
these finite checks succeed, every entry is the actual normal-play nim-value.

## Sources

- A. N. Siegel, [*Misère Games and Misère Quotients*](https://arxiv.org/pdf/math/0612616), arXiv v2 (21 December 2006), Lectures 1–2 for the least-excluded recurrence; the finite table certificate is proved here.
