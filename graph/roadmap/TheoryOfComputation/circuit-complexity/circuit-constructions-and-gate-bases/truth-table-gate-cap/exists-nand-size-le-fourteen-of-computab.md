# Fourteen-gate NAND from any implementation of NAND

Suppose a Boolean basis of operations
with specified finite arities computes binary NAND on its two inputs. Then a single-output
circuit over that very basis computes $\neg(x_0\land x_1)$ in at most $14$ gates, regardless of
primitive arities. Selecting or duplicating input wires is free; nullary gates, if present,
count as gates. No assumption about producing constants with zero inputs is necessary.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The fourteen-gate cap on a realizable two-input NAND is proved here.
