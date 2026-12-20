# A carry stage with shared intermediates

A Boolean circuit on two operand bits and a
carry input, in that order, built entirely from binary NAND. It combines the parity of the
operands with the incoming carry to get the low bit. The high bit reuses two negated
conjunctions already present in that calculation. The high bit is output first.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The NAND carry stage with shared operand parity is defined here.
