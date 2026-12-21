# Fixed-shape binary payload

For a NAND circuit with $n$ inputs, $s$ topologically ordered
gates and $m$ ordered outputs, serialize the two reads of each gate in order, then the $m$
output selections. Each address uses $\lceil\log_2(n+s)\rceil$ bits, most significant first.
The width is zero for at most one wire. Inputs are numbered first, followed by gates. The
counts are supplied separately and cost no payload bits.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The payload layout with externally supplied dimensions is defined here.
