# Syntactic round trip

Serializing a binary NAND circuit and parsing the payload with its
input, gate and output counts recovers that very circuit, with its gate order, both operand
positions, and even repeated output selections unchanged.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. Exact recovery of the ordered circuit after encoding is proved here.
