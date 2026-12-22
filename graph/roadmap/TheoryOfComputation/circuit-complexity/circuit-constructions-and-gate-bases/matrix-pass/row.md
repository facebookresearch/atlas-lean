# A materialized row of a labelled Boolean adjacency matrix

Use conjunction when `allPins` is true, disjunction otherwise; `invert` negates the result.
Two selector vectors name the input bits and internal gate predecessors. A marked row is an
output; one output marker suffices for a decision circuit. Empty conjunction/disjunction gives
constants, and a one-bit disjunction with inversion gives NOT. Slots may be padded with zeros.

## Sources

- Arora and Barak, joint 8 January 2007 draft, §6.1, Definition 6.5 and Theorem 6.7, p. 104, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source specifies circuits by querying their descriptions. The row encoding is defined here.
