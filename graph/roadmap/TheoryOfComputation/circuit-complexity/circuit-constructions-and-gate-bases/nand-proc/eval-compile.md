# Procedure elimination preserves every result bit

For any finite sequence of acyclic
Boolean declarations with finite arities and one output per procedure, let the main circuit
have $n$ inputs and $m$ outputs. At every input tuple, evaluation after compilation with binary
NAND ($\neg(a\land b)$) alone equals evaluation of the main circuit by procedure calls, in the
same output order.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Preservation of all designated outputs by inlining is proved here.
