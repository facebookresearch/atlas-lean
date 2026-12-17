# Post correspondence reduces to white-bordered rectangle tiling by generalized Wang tiles

Let $\Sigma$ be a finite alphabet and let $((u_i,v_i))_{i=1}^{n}$ be a list of Post correspondence dominoes with $n\ge 1$, each $u_i$ and $v_i$ a nonempty word over $\Sigma$. From this list one can compute a finite set $W$ of generalized Wang tiles and a designated color $w$, called white, with the following property. There exist integers $a,b\ge 1$ such that the $a\times b$ grid rectangle is partitioned into integer translates of tiles in $W$, without rotations or reflections, with equal colors on every shared unit edge and color $w$ on every outer boundary unit edge, if and only if there exist an integer $d\ge 1$ and indices $1\le i_j\le n$ for $1\le j\le d$ such that $u_{i_1}\cdots u_{i_d}=v_{i_1}\cdots v_{i_d}$. The dimensions $a$ and $b$ are not part of the input.

## Depends on

- [Generalized Wang tiles](generalized-wang-tile.md)
- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Domino (Post correspondence problem)](../../post-correspondence-problem/domino.md)

## Proof depends on

None.

## Sources

- J. Yang, “Rectangular tileability and complementary tileability are undecidable”, European Journal of Combinatorics 41 (2014), pp. 20–34, doi:10.1016/j.ejc.2014.03.008. Author manuscript arXiv:1212.3380v1, §3, Lemma 3.2, pp. 3–4.
