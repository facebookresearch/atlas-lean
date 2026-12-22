# A fixed NAND interpreter with data-controlled wiring

Fix $n>0$ input bits, $s$ binary
NAND gates, and $m$ output wires for the simulated circuit. The interpreter itself uses only
binary NAND. Its pins take the $n$ data bits followed by $2s+m$ unsigned addresses, each of
width $1+\lfloor\log_2(n+s)\rfloor$, low bit first: left operands, right operands, outputs.
On Boolean bits, NAND returns zero only on the pair $(1,1)$. Gate $j$ reads the $n$ inputs or
any of the first $j$ gate results, then appends its result. Outputs may select a gate or an
input. An unavailable address selects the value on input pin number zero; it does not force
the output word to zero. Such descriptions represent the same wiring as their repaired versions.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The data-controlled pure NAND interpreter for a prescribed circuit shape is defined here.
