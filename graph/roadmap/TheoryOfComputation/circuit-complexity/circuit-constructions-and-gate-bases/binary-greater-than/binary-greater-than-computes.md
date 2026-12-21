# The comparator decides strict numerical order

Split the input into two equal blocks.
Read each block as an unsigned binary numeral with its highest place first. The output is true
precisely when the left value exceeds the right one; equality, including two empty words,
gives false.

## Sources

- B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Correctness of the comparator for strict unsigned order is proved here.
