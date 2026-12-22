# Two quantified address blocks suffice per circuit level

Given a surjective decoder, the alternating pairs of address words recognize exactly the truth
of the designated output at the given depth. Every proposed path costs at most twice the depth
plus one in lookup charges. No enumeration of the gates or their incoming wires occurs along a
single checked path.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The finite-depth converse, counting lookups rather than their implementation time, is proved here.
