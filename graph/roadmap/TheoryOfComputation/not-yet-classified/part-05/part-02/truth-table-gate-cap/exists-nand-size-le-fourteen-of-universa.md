# Uniform bound for a set of fixed-arity Boolean operations

Let $B$ be any subset of
operations $\{0,1\}^k\to\{0,1\}$, all with the same finite arity $k$. Suppose that for each
positive input count $n$ every scalar Boolean function on $n$ bits is computed by a circuit
whose gates are drawn from $B$. Then two-input NAND has such a circuit of size at most $14$,
independent of $k$ and $B$. Only operation gates are counted; input wires are free, but no
constant input bits are supplied. The hypothesis does not require circuits on zero inputs.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The common fourteen-gate bound for complete fixed-arity families is proved here.
