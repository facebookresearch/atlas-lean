# Quadratic simulation when arities are bounded by program length

Consider circuits over
Boolean values whose only operation is two-input NAND. Suppose the simulated program has $s$
gates, $n>0$ input pins with $n≤2s$, and $m≤s$ outputs. For binary addresses of width
$1+\lfloor\log_2(n+s)\rfloor$, with destinations fixed by gate order, the corresponding
interpreter contains at most $72s^2+s$ gates. The count excludes input and output wires.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The quadratic bound under the given restrictions on inputs and outputs is proved here.
