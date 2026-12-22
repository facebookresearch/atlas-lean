# An odd number of errors on every NAND face

Fix a circuit made from binary exclusive-or
and constant $0,1$ gates, one designated output, and a fixed $k$-bit program word. Of the $n$
Boolean data pins choose distinct indices $i,j$ and hold all other bits at any prescribed values.
Let $(a,b)$ run over the four possible settings of $(i,j)$. Compared with NAND, which is false
only at $(1,1)$, the output is wrong on exactly one or exactly three settings. In particular,
its error probability is at least $1/4$ for a uniformly chosen pair, for every fixed program.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The odd disagreement count on each two-bit face for NAND is proved here.
