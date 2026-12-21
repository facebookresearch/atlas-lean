# One-pass address reader for the implicit matrix

Feed a query address most-significant bit first. The accumulator saturates at $V^2$, one past
the last cell, and therefore never stores a huge out-of-range address. End-of-word returns the
matrix bit or no bit on overflow. Leading zeroes and an empty encoding are allowed. Unlike the
accumulator, the read-only input and address streams are not charged as work registers.

## Sources

- address decoding defined here for Arora–Barak, joint 8 January 2007 web draft, §4.4, Theorem 4.16, pp. 85–86, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source requires implicit access to output bits; it does not specify a binary address decoder.
