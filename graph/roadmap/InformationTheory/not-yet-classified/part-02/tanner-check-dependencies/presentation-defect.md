# Separating local row redundancies from global dependencies

For a field $F$, finite variables with decidable equality, finite check, port and row sets,
and local parity-check matrices $H_j$ on ordered views $p_j$, the dimension of the full
space of row relations in the assembled matrix is the sum of two contributions: the kernel
dimension of intrinsic dual assembly for the local codes, and the sum of the row-relation
dimensions within the individual $H_j$. Redundant local presentations therefore do not change
the intrinsic dependency correction to the Tanner dimension.

## Sources

- V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025, §11.4, proof of Lemma 11.4.3, p. 216: its finite binary design bound counts independent local constraints. The two contributions for arbitrary field-valued local matrices, which need not have independent rows, are distinguished and proved here.
