# Gate-count description bound under arity bounds

Fix a gate budget $s ≥ 2$. A binary NAND
circuit with at most $s$ gates, $n ≤ 2s$ inputs and $m ≤ s$ outputs uses at most
$9s\lceil\log_2 s\rceil$ payload bits. The input count, actual gate count and output count
are external; unused inputs and repeated outputs are allowed within these bounds.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The payload bound under the stated restrictions on circuit arities is proved here.
