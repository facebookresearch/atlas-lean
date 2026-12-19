# The bounded tiling filter

The bounded tiling language consists of words

$$
\langle T\rangle\diamond l\diamond t\diamond r\diamond b.
$$

Here $T$ is a finite set of tile types over a finite color set, $\diamond$ denotes the source’s dollar-sign separator, and $l,t,r,b$ list the colors on the left, top, right and bottom sides, respectively. Each list has $n$ entries separated by $\#$. Such a word is positive exactly when there is a map $f:[n]\times[n]\to T$ placing a tile at each cell of the square, with matching colors on every shared edge and the four given color lists on its boundary. Here $[n]=\{1,\ldots,n\}$ and the bottom-left cell is $(1,1)$.

## Depends on

- [Tile-set codes and boundary color lists](tile-set-and-boundary-codes.md)
- [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, Definition 3 and the preceding definition of a tiling function (p. 3).
