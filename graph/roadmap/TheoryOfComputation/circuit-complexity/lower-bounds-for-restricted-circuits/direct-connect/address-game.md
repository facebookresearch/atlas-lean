# Quantifier prefix for proposed gate addresses

For each of $d$ levels, existentially choose a $B$-bit address and then universally choose a
$B$-bit address. After all choices, apply the supplied predicate to the ordered table of pairs.
At depth zero the table is empty. This defines the game independently of any circuit.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The address-quantifier order for this path check is specified here.
