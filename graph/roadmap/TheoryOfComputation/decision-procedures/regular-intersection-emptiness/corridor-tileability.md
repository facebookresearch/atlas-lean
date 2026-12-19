# Tileability of a corridor with prescribed top and bottom colors

Let $T$ be a finite set of tile types over a finite color set $C$, and let $t$ and $b$ be lists of $n$ colors from $C$. The triple $(T,t,b)$ is tileable if and only if there is a finite height $h$ and a tiling $f:[n]\times[h]\to T$ whose tiles match in color along every shared edge, with top edge colors $t$ and bottom edge colors $b$. Here $[m]=\{1,\ldots,m\}$. The width is fixed; the height and the left and right boundary colors are not supplied.

## Depends on

- [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, Definition 4 (p. 4) and the tile conventions preceding Definition 3 (p. 3).
