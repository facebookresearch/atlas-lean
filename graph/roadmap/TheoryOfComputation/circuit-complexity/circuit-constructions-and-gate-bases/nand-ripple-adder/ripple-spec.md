# Exact addition in linear NAND size

For word width $n=k+1$, the ripple circuit uses
$5+9k$ two-input NANDs, at most $9n$. On any input split into two $n$-bit unsigned words, the
ordinary natural number read from all $n+1$ output bits is their sum, without reduction modulo
$2^n$. All three words are in most-significant-bit-first order. The basis has no constants;
at width zero there would be no wire to supply the first gate or an output.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Its exact carry-preserving sum and $5+9k$ gate count are proved here.
