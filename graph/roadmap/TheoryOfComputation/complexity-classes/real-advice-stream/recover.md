# Recovering the whole advice word at a specified input length

For a length $n$ and an upper bound $m$ on its advice length, scan the first $m$ positions in
the row with index $n$. Position $j$ has address $\operatorname{pair}(n,j)$. Preserve false
bits, omit absent slots, and return the resulting bitstring together with its total real-operation
count. Only the pairing and loop control operate on natural numbers.

## Sources

- Arora and Barak, 8 January 2007 draft, Remark 14.20, p. 263, <https://theory.cs.princeton.edu/complexity/book.pdf>. This fixed reader implements the advice recovery part of the source's real-constant simulation; no constant-time indexing is assumed.
