# Direct connections strictly descend within the claimed depth

Every edge in the compiled directory lowers a natural rank, with literals at zero and minterms
at one. All gate ranks are at most the number of quantified rows plus two, even for padded
identifiers carrying unused data. Thus the depth budget is a bound on the graph itself, not
just a cutoff in an evaluator that might otherwise traverse a cycle.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The depth and acyclicity bounds for this particular directory are proved here.
