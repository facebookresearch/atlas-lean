# Inverse-letter polygon types for cyclic words

Fix a free group with a basis $B$ and a finite list of nonempty words in $B\cup B^{-1}$ that are cyclically reduced: no two cyclically consecutive symbols are inverses. A letter occurrence records both the word index and the position in that word. An arc is an ordered pair of occurrences whose symbols are inverses. A polygon type of length $k$ is a cyclic list $(\alpha_0,\ldots,\alpha_{k-1})$ of $k\ge 1$ pairwise distinct arcs, taken up to cyclic rotation. For every $0\le i<k$, the second occurrence of $\alpha_i$ must immediately precede the first occurrence of $\alpha_{(i+1)\bmod k}$ in the same cyclic word.

## Depends on

- [Free group](../../../free-groups/free-group.md)

## Proof depends on

None.

## Sources

- Danny Calegari, Stable commutator length is rational in free groups, J. Amer. Math. Soc. 22 (2009), 941–961, doi:10.1090/S0894-0347-09-00634-1; arXiv:0802.1352v3, Section 4, Definition 4.1.
