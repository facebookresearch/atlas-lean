# Quantified row predicates compile to shallow exponential-size circuits

For $d$ quantifier flags, the output gate evaluated through $d+2$ internal levels agrees with
the row game on every input. The directory has exactly $4(n+1)(d+1)2^{n+dw}$ padded names.
The last two levels implement an or of accepting input minterms and an and of signed literals.
Exponential gate enumeration is not required to answer a type or connection query.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. This finite forward translation and its padded address count are proved here.
