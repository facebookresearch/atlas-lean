# Aperiodic NW-deterministic tile sets exist

Some tile set in which every tile is determined by the colors of its north and west edges admits a valid tiling of the
plane, but no valid periodic tiling.

A tile set $T$ is a finite set of [Wang tiles](wang-tiles-and-valid-tilings.md), each tile $t$ carrying colors $t_N$,
$t_E$, $t_S$ and $t_W$ on its north, east, south and west edge. It is *NW-deterministic* when any two tiles
$s, t \in T$ with $s_N = t_N$ and $s_W = t_W$ are equal. A tiling $\mathbb{Z}^2 \to T$ is *periodic* when it is
invariant under two non-parallel translations of $\mathbb{Z}^2$, and $T$ is *aperiodic* when it admits a valid tiling
but no valid periodic tiling. The lecture notes quoted below call a tiling periodic when a single nonzero
translation leaves it invariant, and strongly periodic in the sense used here; by their Proposition 29 a tile set
with a valid tiling of the first kind has one of the second, so aperiodicity is the same property under either
convention.

**Theorem (Kari).** Some NW-deterministic tile set is aperiodic. Both halves of aperiodicity are asserted: the tile
set admits a valid tiling of the plane, and none of its valid tilings is periodic. Since an NW-deterministic tile set
is a tile set, this strengthens [Aperiodic tile sets exist](aperiodic-tile-sets-exist.md).

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)

## Proof depends on

- [The tiling problem for NW-deterministic tile sets is undecidable](nw-deterministic-tiling-problem-is-undecidable.md)

## Remarks

The source's claims beyond the statement above. Kari's lecture notes exhibit a witness and a sharper form. Of the
16-tile set of Figure 23 they say: "Amman's aperiodic tile set from 1977 shown in Figure 23 is easily verified
NW-deterministic (and simultaneously also SE-deterministic!) We skip the proof of its aperiodicity, see for example
Grünbaum, Shephard: Tilings and Patterns." (Section 2.7). They also state, for tile sets determined by the colors of
each of the four pairs of adjacent edges: "There is an aperiodic set of Wang tiles that is NW-, NE-, SW- and
SE-deterministic." (Proposition 31, proof skipped there).

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005, doi:[10.1016/j.tcs.2004.11.021](https://doi.org/10.1016/j.tcs.2004.11.021): Section 2.8, the definition of aperiodic tile sets, the definition of NW-deterministic tile sets and the second sentence of Theorem 5, which the survey credits to J. Kari, "The nilpotency problem of one-dimensional cellular automata", *SIAM Journal on Computing* 21:571–586, 1992 (the original; not read here).
- J. Kari, *Cellular automata* lecture notes, University of Turku, Section 2.7, the definition of aperiodic tile sets, Amman's tile set of Figure 23 and Proposition 31; read 2026-12-12 at <https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2026/02/fullnotes.pdf>.
