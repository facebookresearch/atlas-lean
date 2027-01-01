# Matched vertical connector blocks stack eight layers apart

Let $Q$ be the standard functional cube, let $H=\{0,\ldots,7\}^2$, and write $e=(0,0,1)$. Prescribe a nonempty dent pattern $E\subseteq\{(x,y,z)\in Q:5\le z\le7\}$ such that $(x,y,z)\in E$ and $z<7$ imply $(x,y,z+1)\in E$. Let $r(x,y,z)=(y,7-x,z)$. For each profile $F\in\{E,r(E),r^2(E)\}$, let $B_F=(Q\setminus F)\cup(F-8e)$, where $F-8e=\{p-8e:p\in F\}$. The bottom bump is therefore attached directly below the same columns as the top dent. A family of placed blocks of the form $B_F+se$, with $s\in\mathbb Z$, is a pairwise disjoint partition of the column $H\times\mathbb Z$ if and only if, for one profile $F_0\in\{E,r(E),r^2(E)\}$ and one integer $t$, its placed blocks are exactly $B_{F_0}+(t+8k)e$ for $k\in\mathbb Z$. The profiles define the available shapes; no rotation of a placed block is allowed. The source's own connector dents are explicit masks whose missing-cell counts decrease from layer to layer (36, 21 and 1), so they are not of this upward-closed kind; matching these blocks with the source's tiles is left until the masks are specified.

## Depends on

- [Horizontal halves of a functional cube](functional-cube-halves.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)

## Proof depends on

None.

## Sources

- C. Yang and Z. Zhang, "Undecidability of translational tiling of the 3-dimensional space with a set of 6 polycubes", Proceedings of the American Mathematical Society 153(8):3541–3554 (2025), doi:10.1090/proc/17186; arXiv:2408.02196v1, Section 2, Figure 9 and accompanying text, pp. 5–6; Section 3.1, vertical matching of the meat, jaw and filler, p. 9; Section 3.2, third bullet, p. 11.
