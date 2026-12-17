# Decode a polynomial-length bit name into a gate address

Split the name into unary tag, input index and row-count fields, followed by a candidate input
and a rectangular row-major payload. The first zero ends a unary field; an all-one field takes
its largest value. The decoder consumes $3+2n+d+dw$ bits regardless of the circuit's gate count.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The fixed-width decoder for these gate names is defined here.
