# Exact payload length

A circuit with $n$ inputs, $s$ gates all computing binary NAND, and
$m$ designated outputs occupies $(2s + m)\lceil\log_2(n+s)\rceil$ bits in this fixed-shape
format. The field width is zero if $n+s ≤ 1$; no counts are included in the payload.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The exact length of this payload, excluding the dimensions, is proved here.
