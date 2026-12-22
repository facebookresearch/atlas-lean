# Gate budget for interpreting binary addresses

For $n>0$ Boolean inputs, $s$ binary
NAND instructions and $m$ designated wires, the interpreter uses at most
$8(2s+m)(n+s)+s$ two-input NAND gates. Size counts operations, not pins or output designations.
There is no restriction here on the number of unused inputs or repeated output selections.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The stated gate budget for this interpreter is proved here.
