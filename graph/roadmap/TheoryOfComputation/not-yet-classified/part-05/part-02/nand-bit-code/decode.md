# Checked decoding of NAND syntax

Given external counts $n$ (inputs), $s$ (gates) and $m$
(outputs), parse two big-endian addresses per gate, then $m$ output addresses, each of width
$\lceil\log_2(n+s)\rceil$ (zero for at most one wire). Inputs come before gates in the
numbering. Truncation, surplus bits, and references outside the wires available at a read
cause decoding to fail.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The shape-indexed checked decoder is defined here.
