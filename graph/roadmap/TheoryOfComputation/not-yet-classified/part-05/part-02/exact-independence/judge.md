# Two-mask verifier for optimum independent-set size

Given an encoded graph instance $x$, a proposed witness $u$ and a challenge $v$, check that $u$
selects an independent set of the stated size and that $v$ fails the same test after incrementing
the target. Extra bits beyond the vertex count are ignored by each set test; a short witness
cannot pass. A malformed graph never passes the first test.

## Sources

- Arora–Barak, 8 January 2007 joint web draft, §5.1, Examples 5.2–5.3, p. 92, <https://theory.cs.princeton.edu/complexity/book.pdf>. The book rules out all larger sets; here it suffices to test sets of size exactly one more than the target.
