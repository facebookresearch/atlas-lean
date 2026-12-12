# Tile-set codes and boundary color lists

Wolf denotes a proper encoding of a finite tile set $T$ by $\langle T\rangle$. A tile type is an ordered tuple $(w,n,e,s)$ of colors from a finite set $C$: west, north, east and south. Tiles may be reused, but not rotated or reflected. In the square encoding, a boundary with successive colors $c_1,\ldots,c_m$ is recorded as $c_1\#\cdots\#c_m$. In the square problem the four boundaries are recorded separately; in the corridor problem only the top and bottom are given.

## Depends on

- [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Expansion

Specify the word code for $\langle T\rangle$ and its colors, distinguishing the color data from the list and field separators. Section 3 takes the tile-set code as given; Definition 3 displays the square boundary fields, while Definition 4 gives the corridor boundary data.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, tile conventions and Definitions 3–4 (pp. 3–4).
