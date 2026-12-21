# Every gate is selectable by a short Boolean address

For input width $n$, $d$ witness rows and row width $w$, every padded gate address has a binary
representative of length $3+2n+d+dw$. In particular the path test can quantify over bits rather
than using one variable for each gate in the exponential circuit.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. Surjectivity of the chosen address decoder is proved here.
