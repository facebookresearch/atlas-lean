# Plane tiling is undecidable for four-way deterministic tile sets with no periodic tiling

There is no algorithm that, on every finite [four-way deterministic Wang tile set](four-way-deterministic-wang-tile-sets.md) $T$ promised to admit no periodic valid tiling, halts and correctly decides whether $T$ admits a valid tiling of the whole plane $\mathbb Z^2$. Here *periodic* means that a valid tiling $f$ has some nonzero $v\in\mathbb Z^2$ with $f(x+v)=f(x)$ for every $x\in\mathbb Z^2$.

This is a promise problem. The promise does not require $T$ to tile the plane, and the algorithm's behavior outside the promised class is unrestricted.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Four-way deterministic Wang tile sets](four-way-deterministic-wang-tile-sets.md)

## Expansion

The proof of Theorem 4.7 in D'Angeli, Rodaro and Wächter states this promised tiling problem and attributes its undecidability to Lukkarila. Its reduction outline, however, says that a four-way deterministic layered tile set tiles exactly when a Turing machine halts. The checked earlier construction has the correct non-halting polarity but proves only NE- and SW-determinism; the [two-corner theorem](plane-tiling-is-undecidable-for-ne-and-sw-deterministic-wang-tile-sets.md) records that weaker result. No checked source here therefore supplies the combined effective equivalence needed as a proof dependency for the four-way promise theorem.

The source's Turing-machine model also differs from the multi-stack-machine/partial-recursive-code model used by the existing [Halting is undecidable](../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md) page. No page in this graph supplies the required effective bridge, so that differently stated theorem is deliberately not a proof dependency. This page remains a node until both the four-way construction and the machine-model bridge are settled.

The proof of Theorem 4.7 calls a tile set *aperiodic* whenever it has no periodic tiling, even if it has no tiling at all. The linked Wang-tile page instead requires an aperiodic tile set to admit a tiling. The promise above spells out the source's broader condition rather than conflating the two definitions.

## Sources

- Ville Lukkarila, "The 4-way deterministic tiling problem is undecidable", *Theoretical Computer Science* 410(16):1516–1533, 2009, doi:[10.1016/j.tcs.2008.12.006](https://doi.org/10.1016/j.tcs.2008.12.006): the published main result named in the title; its full text was not available from the publisher during this expansion, so no construction detail from it is asserted here.
- Daniele D'Angeli, Emanuele Rodaro and Jan Philipp Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237(1):15–52, 2020, doi:[10.1007/s11856-020-1972-5](https://doi.org/10.1007/s11856-020-1972-5); arXiv:1712.07408v3, Section 4, p. 24 for periodicity, aperiodicity and four-way determinism, and the proof of Theorem 4.7 on pp. 25–26 for the promised tiling problem and the problematic reduction outline.
