# A single finite real machine decides an arbitrary unary language

For any prescribed bits $s(0),s(1),\ldots$ there is one fixed exact-real register program with
one family-dependent constant and five small integer constants. On an input consisting of $i$
zeros it halts with the single real output bit $s(i)$ within $6i+11$ instruction dispatches.
It uses neither division, a floor operation nor an address derived from a real number.

## Sources

- Arora and Barak, 8 January 2007 draft, Example 14.1, p. 255, and Remark 14.20, p. 263, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source explains why exact comparisons and arbitrary real constants permit even noncomputable decision problems. This proves the unary instance inside the register-machine semantics, with an explicit program and time bound.
