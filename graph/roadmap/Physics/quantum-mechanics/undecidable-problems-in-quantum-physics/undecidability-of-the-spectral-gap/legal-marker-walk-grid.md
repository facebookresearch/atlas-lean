# Path factors of a bounded marker walk

Let $s$ be a properly bounded signature with no consecutive markers on $N\ge3$ sites. Write $w_1,\ldots,w_k$ for its interior widths. The three-symbol Hamiltonian $H=W+P+B$ preserves the sector of $s$ and its legal subspace $\ker P$ within that sector. On the legal subspace, identify the word $F^jO^{w_i-j}$ in segment $i$ with position $j$, for $1\le j\le w_i$.

In these coordinates the restriction of $H$ is

$$
-4I+\sum_{i=1}^k I\otimes L_{w_i}\otimes I,
$$

where $L_w$ is the unit-weight Laplacian on the path $1,\ldots,w$ and the identities in each summand cover all earlier and later factors. On the orthogonal complement of the legal subspace within this sector the lower bound is $-2I$.

## Depends on

- [Marker signatures and bounded tape segments](marker-signature-sectors.md)
- [Local moves and penalties of the three-symbol marker walk](three-symbol-marker-walk.md)
- [Weighted Laplacian of a multigraph](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/laplacian.md)
- [Kronecker product of matrices](../../../../LinearAlgebra/matrix-algebra/kronecker-products-and-vectorization/kronecker.md)

## Proof depends on

- [The Laplacian of nonnegative weights is positive semidefinite](../../../../GraphTheory/algebraic-graph-theory/spectral-expansion-and-cheeger-inequalities/graph-laplacians-and-cheeger-s-inequality/pos-semidef-laplacian.md)

## Sources

- J. Bausch, T. S. Cubitt, A. Lucia and D. Perez-Garcia, [*Undecidability of the spectral gap in one dimension*](https://arxiv.org/pdf/1810.01858v2), Physical Review X 10 (2020), 031038; read in arXiv:1810.01858v2, whose numbering and pages are used: §IV.D, Lemma 4, (6)–(7), p. 9.
