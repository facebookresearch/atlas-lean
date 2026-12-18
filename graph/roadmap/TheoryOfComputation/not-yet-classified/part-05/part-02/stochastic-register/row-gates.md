# Gate budget for a three-output sampling row

For a threshold tree with $b$ bits per bank and three-bit leaves, count three constant gates
at each leaf. At an internal node charge $b+13$ plus both child budgets for the threshold and
multiplexers. Coins and the final eight-way row decoder are excluded.

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, 8 January 2007 web draft, §20.2, Theorem 20.7 and its proof, pp. 407–408, <https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives a polynomial simulation, not this gate convention. The explicit row budget is defined here.
