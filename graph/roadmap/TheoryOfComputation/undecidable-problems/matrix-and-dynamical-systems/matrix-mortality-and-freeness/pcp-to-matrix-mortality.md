# Paterson's reduction from Post correspondence to 3 × 3 mortality

As recalled by Choffrut and Karhumäki, Paterson (1970) reduces the Post correspondence problem
to mortality of $3\times 3$ integer matrices. The reduction is a computable map taking each finite
list $P$ of pairs of words over a finite alphabet to a finite set $E(P)\subseteq\mathbb Z^{3\times 3}$.
There exists a nonempty sequence of pairs from $P$ whose top and bottom words have equal
concatenations if and only if some nonempty product of matrices from $E(P)$ is zero.
Repetitions are allowed in both sequences.

## Depends on

- [Post correspondence instances and their nonempty solutions](../../post-correspondence-problem/pcp.md)
- [Mortality for finite sets of integer matrices](the-matrix-mortality-problem.md)
- [Computability on codes in a many-one reduction](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Multiplicativity and injectivity of a faithful word-pair representation](word-pair-matrices.md)
- [Correspondence with a prescribed first pair as mortality of 3 × 3 matrices](first-pair-correspondence-as-mortality.md)
- [Mortality with rank-one generators sharing a column factor](mortality-with-a-common-column.md)
- [Primitive recursive coding of a finite type](../../../computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/primcodable-of-fintype.md)
- [Recursive functions are Turing-computable](../../../equivalence-of-models/equivalence-of-turing-machines-and-recursive-fun/tm2-computable-of-computable.md)

## Sources

- C. Choffrut and J. Karhumäki, "Some decision problems on integer matrices", *RAIRO – Theoretical Informatics and Applications* 39(1):125–131, 2005, doi:10.1051/ita:2005007: Section 1 (undecidability of mortality in dimension 3, citing Paterson) and Section 2 (the faithful representation of a product of two free monoids in $3 \times 3$ matrices). Read in the open-access copy https://www.numdam.org/item/10.1051/ita:2005007.pdf (the published version).
- M. S. Paterson, "Unsolvability in 3 × 3 matrices", *Studies in Applied Mathematics* 49(1), 1970, pp. 105–107 (the original proof, cited by the source above; not read here).
