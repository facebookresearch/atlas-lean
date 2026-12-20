# A comparator with one output

Put the left word on the first $n$ input wires and the
right word on the next $n$, with each leading bit first. At positive widths the circuit starts
at the least significant pair and uses only AND, OR and NOT. With no input bits it instead
supplies its output from a single false gate.

## Sources

- B. Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The circuit for strict comparison, including its zero-width case, is defined here.
