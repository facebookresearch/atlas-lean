# Only the final LZ78 phrase can repeat

Let $w_1,\ldots,w_m$ be the LZ78 incremental parse of a nonempty finite word over a finite alphabet $A$ with $|A|\ge 2$. While the unread suffix is nonempty, output and remove its shortest nonempty prefix that is not an earlier phrase, if one exists. Otherwise output the entire unread suffix and stop. When the unread suffix is empty, stop without emitting another phrase. The first $m-1$ phrases are pairwise distinct, and $w_m$ equals an earlier phrase exactly when the parser takes the entire unread suffix because no new prefix exists.

## Depends on

- [LZ78 incremental parsing](../../ComputerScience/not-yet-classified/lz78/parse.md)

## Proof depends on

None.

## Sources

- J. Ziv and A. Lempel, "Compression of individual sequences via variable-rate coding," IEEE Transactions on Information Theory 24(5) (1978), 530–536, Section II, proof of Theorem 2, incremental parsing (12) and the following paragraph, p. 533.
