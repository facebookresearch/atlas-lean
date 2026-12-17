# Ripple addition with a NAND-only first stage

At width $n=k+1$, put two unsigned words
on consecutive blocks of $n$ pins, most significant bit first. A half-adder processes their
lowest bits. Each successive full-adder consumes the next pair and the preceding carry. The
$n+1$ output bits run from the final carry down to the least significant sum bit. Every gate
is binary NAND; no zero carry wire is supplied externally.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The ripple circuit with one half-adder followed by full adders is defined here.
