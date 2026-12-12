# Plane tiling is undecidable for NE- and SW-deterministic Wang tile sets

There is no algorithm that decides, for every finite [Wang tile set](wang-tiles-and-valid-tilings.md) $T$ that is both NE-deterministic and SW-deterministic, whether $T$ admits a valid tiling of the whole plane $\mathbb Z^2$. Here NE-deterministic means that the map $t\mapsto(t_N,t_E)$ is injective on $T$, and SW-deterministic means that $t\mapsto(t_S,t_W)$ is injective on $T$.

This asserts determinism at the two opposite corners NE and SW. It does not assert NW- or SE-determinism and hence does not assert [four-way determinism](four-way-deterministic-wang-tile-sets.md).

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)

## Proof depends on

- [A four-way deterministic aperiodic Wang tile set exists](four-way-deterministic-aperiodic-wang-tile-set-exists.md)

## Expansion

The checked construction starts with a deterministic Turing machine $M=(S,\Gamma,\delta,q_0)$ with finite state set $S$, finite tape alphabet $\Gamma$ containing a blank symbol $\varepsilon$, a two-way-infinite tape and a partial transition map

$$
\delta:S\times\Gamma\rightharpoonup S\times\Gamma\times\{L,R\}.
$$

The machine starts in state $q_0$ on an all-blank tape, moves left or right at every defined step, and halts exactly when $\delta$ is undefined at the current state and symbol. Theorem 2.2 of the technical report constructs an NE- and SW-deterministic tile set with a distinguished seed tile; it has a valid plane tiling containing that seed exactly when the blank-tape computation does not halt. Sections 3.1–3.7 then use six layers, beginning with the Kari–Papasoglu hierarchy, to force copies of the seed at all scales and remove the seed requirement while preserving tileability. Layer 2 is only proved NE- and SW-deterministic, so the report proves only those two determinism properties for the resulting sandwich tile set.

The proof occupies two sections and a chain of construction lemmas. This page remains a node until pages isolate the diagonal machine simulation, deterministic recognition of free regions and color routing between those regions.

The proof of Theorem 4.7 in D'Angeli, Rodaro and Wächter instead describes a four-way deterministic layered construction but says that it tiles exactly when the machine *halts*. The checked construction has the opposite polarity, and plane tileability is co-recursively enumerable by compactness, so the printed halting polarity cannot supply such an effective reduction. No checked source here establishes the combined claim that a four-way deterministic output tiles exactly when this blank-tape machine does not halt.

## Sources

- Ville Lukkarila, "The 4-way deterministic tiling problem is undecidable", *Theoretical Computer Science* 410(16):1516–1533, 2009, doi:[10.1016/j.tcs.2008.12.006](https://doi.org/10.1016/j.tcs.2008.12.006): the published main result is stronger than the two-corner statement above; its full text was not available from the publisher during this expansion, so no proof detail from it is used here.
- Ville Lukkarila, "On the Tiling Problem and Reversible Cellular Automata", TUCS Technical Report 788, 2006, <http://oldtucs.abo.fi/publications/attachment.php?fname=TR788.pdf>: proof detail only, not a settling source—Section 2.2 for the machine conventions, Theorem 2.2 and Corollary 2.2.1 for the seeded non-halting simulation, and Theorem 3.1 with Sections 3.1–3.7 for removal of the seed and simultaneous NE/SW determinism. The report explicitly leaves four-way deterministic undecidability open.
- Daniele D'Angeli, Emanuele Rodaro and Jan Philipp Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237(1):15–52, 2020, doi:[10.1007/s11856-020-1972-5](https://doi.org/10.1007/s11856-020-1972-5); arXiv:1712.07408v3, proof of Theorem 4.7 on pp. 25–26, for the four-way layered-construction claim and the reversed polarity discussed above.
