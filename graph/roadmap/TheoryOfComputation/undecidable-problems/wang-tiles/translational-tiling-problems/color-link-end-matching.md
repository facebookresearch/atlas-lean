# A straight link fills an outer channel exactly at matching color heights

Use coordinates in which the first horizontal axis runs along the link. Fix an integer $m\ge1$ and a dent pattern $D$ as in the complementary color-block definition, expressed in these coordinates. Write $e=(0,0,1)$ and set $P=\{8,\ldots,8m+7\}\times\{0,\ldots,7\}$, $a_0=(0,0,0)$, and $a_1=(8(m+1),0,0)$. For a cell set $X$ and a lattice vector $v$, write $X+v=\{p+v:p\in X\}$. The link consists of the row of $m$ full functional cubes $P\times\{0,\ldots,7\}$ together with the two end blocks $C_D+a_0$ and $C_D+a_1$. For each $i\in\{0,1\}$, choose a height phase $h_i\in\{0,4\}$: in the end column at $a_i$ the exposed dented blocks are $c_D+a_i+(h_i+8k)e$, one per $k\in\mathbb Z$. Define the open channel to consist of the full middle shaft $P\times\mathbb Z$ and, in each end column, the cells not occupied by those dented blocks. The channel admits a pairwise disjoint partition by integer translates of the link if and only if $h_0=h_1$. For common phase $h$, the placements are the shifts by $(h+8k)e$ for all $k\in\mathbb Z$. Relative to floors with layer sets $\{8k,\ldots,8k+7\}$, the link bodies lie within one floor when $h=0$ and cross a floor boundary when $h=4$. The criterion uses the same end and dent profile in the chosen orientation; it does not assume that $D$ is invariant under a quarter turn.

## Depends on

- [Horizontal halves of a functional cube](functional-cube-halves.md)
- [Complementary dented and bumped color half-cubes](complementary-color-half-cubes.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Sources

- C. Yang and Z. Zhang, "Undecidability of translational tiling of the 3-dimensional space with a set of 6 polycubes", Proceedings of the American Mathematical Society 153(8):3541–3554 (2025), doi:10.1090/proc/17186; arXiv:2408.02196v1, Section 3.1, link construction and Figure 14, p. 9; Section 3.2, final bullet, Remark 1, and Figure 16, p. 11.
