# Direct-connect gate directory

For $n$ input bits and an address type $A$, type lookup gives a signed input literal (variable
and required bit), or a gate polarity: true for an unbounded disjunction, false for conjunction.
A second lookup tests whether the proposed child is wired to the parent. An empty disjunction
is false and an empty conjunction true. No internal negation gate is needed.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The finite gate-directory representation is defined here.
