# From a Wang tile cycle to an inconsistent substitution

Given a finite Wang tile set $T$, form the domino-to-domino substitution
$\sigma_T$ on $T\times\{\rightarrow,\uparrow,\leftarrow,\downarrow\}$. Its
base rule sends each decorated tile to one cell of that same type at the
origin. Its starting patterns are precisely the horizontal or vertical pairs
whose edge colors match and in which exactly one arrow points at the other
cell. The rule places the image of the pointing tile immediately to the left
of the image of the tile it points to.

Then $T$ admits a weak cycle tiling if and only if $\sigma_T$ is **not**
consistent.

## Proof

On a tiled cycle $(a_1,\ldots,a_n)$ with $a_n=a_1$, give each tile the arrow
toward its successor. The resulting loop has image vector $(n-1,0)$: each of
its $n-1$ steps places the next image one unit to the right. Conversely, in
the absence of a tiled cycle there is no nontrivial simple cycle of starting
dominoes. The loop criterion gives consistency in this case.

## Depends on

- [Weak cycle tilings by Wang tiles](weak-cycle-tilings.md)
- [Combinatorial substitutions, consistency and overlapping](combinatorial-substitutions-and-consistency.md)

## Proof depends on

- [The loop criterion for consistency](loop-criterion-for-consistency.md)

## Sources

- T. Jolivet and J. Kari, [“Consistency of multidimensional combinatorial substitutions”](https://doi.org/10.1016/j.tcs.2012.03.050), *Theoretical Computer Science* 454 (2012), 178–188. [arXiv:1112.1841v2](https://arxiv.org/abs/1112.1841v2), §3.1, proof of Theorem 3.1, p. 7 (the two rule diagrams and the equivalence).
