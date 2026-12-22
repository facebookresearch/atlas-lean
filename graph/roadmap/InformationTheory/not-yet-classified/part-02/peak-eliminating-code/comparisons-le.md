# Comparison budget for the explicit-table encoder

On a word of length $d$ with $N$ explicitly listed tickets, the algorithm uses at most
$2N+3d+1$ comparisons: at most two word comparisons per ticket, at most $d+1$ integer tests
of the heavy threshold and at most $2d$ midpoint comparisons. Each word comparison inspects at
most $d+1$ paired positions. The arithmetic uses counting, doubling and subtraction of
nonnegative integers; the current interval endpoints are at most $N$ before doubling. Thus
this is a polynomial procedure in the explicit input size, not a bound for succinct tables.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §15.2, Lemma 15.9, p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>. For a polynomial-time computable distribution the text gives an injective code of length at most $|x|+1$ with each output mass at most $2^{1-|y|}$. The bound of $2N+3d+1$ word or integer comparisons is proved here for $N$ listed tickets; no such cost is stated by the source.
