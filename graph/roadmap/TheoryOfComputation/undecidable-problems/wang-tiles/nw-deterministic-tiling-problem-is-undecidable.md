# The tiling problem for NW-deterministic tile sets is undecidable

No algorithm decides whether a given NW-deterministic tile set admits a valid tiling of the plane.

A tile set $T$ is a finite set of [Wang tiles](wang-tiles-and-valid-tilings.md), each tile $t$ carrying colors $t_N$,
$t_E$, $t_S$ and $t_W$ on its north, east, south and west edge; $T$ admits a valid tiling when some map
$\mathbb{Z}^2 \to T$ gives every tile the colors of its four neighbors on their common edges, and $T$ is
*NW-deterministic* when any two tiles $s, t \in T$ with $s_N = t_N$ and $s_W = t_W$ are equal, that is, when a tile is
determined by the colors of its north and west edges.

**Theorem (Kari).** The tiling problem restricted to NW-deterministic tile sets is undecidable: no algorithm, given a
finite NW-deterministic tile set, halts and answers correctly whether it admits a valid tiling of the plane. Since
every NW-deterministic tile set is a tile set, this is a stronger statement than the undecidability of
[the tiling problem](the-tiling-problem-is-undecidable.md) over all finite tile sets; nothing is claimed about an
algorithm's behavior on tile sets that are not NW-deterministic.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](the-tiling-problem-is-undecidable.md)

## Expansion

This page becomes ready once:

- The construction in J. Kari, "The nilpotency problem of one-dimensional cellular automata", *SIAM Journal on Computing* 21:571–586, 1992, of NW-deterministic tile sets whose tileability is undecidable; its structure is not checked here, since that paper was not read (proof prerequisite and source check; not yet stated). The `## Proof depends on` edge above is inherited from the node this page expands and is provisional until that construction is read: undecidability of the tiling problem over all finite tile sets does not by itself give the statement for NW-deterministic ones.

## Remarks

The source's claims beyond the statement above. Kari's lecture notes state a sharper form for the decision problem
whose instance is "A NW-deterministic set $T$ of Wang tiles" and whose question is "Does there exist a valid tiling ?":
"The NW-deterministic tiling problem is undecidable. More precisely, the problem is not semi-decidable but its
complement is semi-decidable." (Proposition 40 of the lecture notes cited below).

## Sources

- J. Kari, "Theory of cellular automata: a survey", *Theoretical Computer Science* 334(1–3):3–33, 2005, doi:[10.1016/j.tcs.2004.11.021](https://doi.org/10.1016/j.tcs.2004.11.021): Section 2.8, the definition of NW-deterministic tile sets and the first sentence of Theorem 5, which the survey credits to J. Kari, "The nilpotency problem of one-dimensional cellular automata", *SIAM Journal on Computing* 21:571–586, 1992 (the original proof; not read here).
- J. Kari, *Cellular automata* lecture notes, University of Turku, Spring 2026, Section 3.3, the NW-deterministic tiling problem and Proposition 40; read 2026-12-12 at <https://users.utu.fi/jkari/wp-content/uploads/sites/1251/2026/02/fullnotes.pdf>.
