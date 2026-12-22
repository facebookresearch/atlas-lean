# Young projectors

Let $\lambda$ be a [partition](young-diagrams-and-tableaux.md) of a positive integer $n$, with [row subgroup $P_\lambda$ and column subgroup $Q_\lambda$](row-and-column-subgroups.md) in the symmetric group $S_n$. In the complex group algebra $\mathbb{C}[S_n]$, the *Young projectors* of $\lambda$ are

$$a_\lambda = \frac{1}{|P_\lambda|} \sum_{g \in P_\lambda} g, \qquad b_\lambda = \frac{1}{|Q_\lambda|} \sum_{g \in Q_\lambda} (-1)^g g,$$

where $(-1)^g \in \{1, -1\}$ is the sign of the permutation $g$. Their product is the element

$$c_\lambda = a_\lambda b_\lambda \in \mathbb{C}[S_n].$$

## Depends on

- [Partitions, Young diagrams and Young tableaux](young-diagrams-and-tableaux.md)
- [Row and column subgroups of a Young tableau](row-and-column-subgroups.md)
- [Symmetric group: the group of permutations of a set](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.12, p. 113.
- P. Etingof et al., *Introduction to Representation Theory*, arXiv:0901.0827v5, §4.12, p. 58.
- S. Keppeler and M. Sjödahl, [*Hermitian Young Operators*](https://arxiv.org/pdf/1307.6147v1), §III, (2), p. 3 (unaveraged row and alternating column sums), and §IV, (9)–(11), p. 5 (factorial normalization of the individual symmetrizers).
