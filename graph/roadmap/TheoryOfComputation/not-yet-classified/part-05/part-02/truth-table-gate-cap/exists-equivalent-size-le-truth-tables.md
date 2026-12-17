# Boolean circuit compression including projections

Fix an arbitrary Boolean gate basis:
each symbol has a specified finite arity and a Boolean operation of that arity, with no common
fan-in bound required. Every circuit over it on $n$ input bits and $m$ designated outputs has
an equivalent circuit over the same basis using at most $\max\{2^{2^n}-n,0\}$ gates. Here gates
cost one, including available nullary constants; inputs, fan-out, and output selectors cost
nothing. Repeated outputs are allowed. No completeness assumption is needed.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The compression bound with the input projections already available is proved here.
