# The corridor tiling filter

An instance consists of an encoded finite tile set $T$ over a finite color set, a top edge coloring and a bottom edge coloring, each of the same length $n$. It belongs to the corridor tiling language exactly when there is a finite height $h$ and a tiling $f:[n]\times[h]\to T$ with matching colors on shared edges and with those top and bottom colors. Here $[m]=\{1,\ldots,m\}$. The width is specified by the two colorings; neither the height nor a left or right boundary coloring is supplied.

## Depends on

- [Tile-set codes and boundary color lists](tile-set-and-boundary-codes.md)
- [Wang tiles and valid tilings](../../undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md)

## Proof depends on

None.

## Sources

- Petra Wolf, [“From decidability to undecidability by considering regular sets of instances”](https://doi.org/10.1016/j.tcs.2021.11.006), *Theoretical Computer Science* 899 (2022), 25–38. [arXiv:1906.08027v2](https://arxiv.org/abs/1906.08027v2), §3, Definition 4 and the proof of Corollary 1 (p. 4).
