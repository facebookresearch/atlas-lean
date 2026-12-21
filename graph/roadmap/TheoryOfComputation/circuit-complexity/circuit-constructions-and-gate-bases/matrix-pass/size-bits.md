# Binary size field of an implicit circuit family

Tag 5 asks for one bit of SIZE, least significant first. Specify a width $s$ containing the
true gate count $m$, and require the same bounded machine to halt correctly on all $s$ queries.
It need not answer any TYPE or EDGE query yet to recover the number of actual gate rows.

## Sources

- SIZE in Arora–Barak, joint 8 January 2007 draft, §6.1, Definition 6.5, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. The word framing is defined here.
