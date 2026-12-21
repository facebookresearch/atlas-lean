# Expanded cost per operation

In a finite library of acyclic single-result Boolean
procedures with natural-number arities, charge one gate for binary NAND ($\neg(a\land b)$).
Charge each call the sum of the earlier operation costs over its straight-line body, counting
occurrences rather than distinct callees. An input returned by an empty body needs no gate.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The recursively expanded cost charged to an operation is defined here.
