# Padded gate names for the quantified-predicate construction

A name has a two-bit tag, an input-index field through $n$, a prefix length through $d$,
a candidate $n$-bit input and $d$ rows of $w$ bits. Unused fields produce duplicate gates;
they are counted, not silently identified. Tags zero and one stand for the two literal signs,
two for an input minterm, and three for a witness prefix. An out-of-range literal is a minterm.

## Sources

- Arora–Barak, 8 January 2007 draft, §6.6, Def. 6.28 and Thm. 6.29, p. 111, <https://theory.cs.princeton.edu/complexity/book.pdf>. The theorem uses constant-depth, exponential-size, direct-connect uniform AND/OR circuits with input-level negations. The padded gate-address format is defined here.
