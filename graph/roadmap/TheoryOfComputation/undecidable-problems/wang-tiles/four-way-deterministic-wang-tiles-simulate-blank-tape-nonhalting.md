# Four-way deterministic Wang tiles simulate blank-tape nonhalting

For every deterministic Turing machine $M$ started on a blank tape in Lukkarila's machine model, one can effectively construct a finite [four-way deterministic Wang tile set](four-way-deterministic-wang-tile-sets.md) $T_M$ with these properties:

1. $T_M$ admits a valid tiling of the whole plane $\mathbb Z^2$ if and only if the blank-tape computation of $M$ does not halt.
2. Every valid $T_M$-tiling projects, through its first layer, to a tiling by the Kari–Papasoglu tile set. Consequently no valid $T_M$-tiling has a nonzero period vector.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Four-way deterministic Wang tile sets](four-way-deterministic-wang-tile-sets.md)

## Proof depends on

- [A four-way deterministic aperiodic Wang tile set exists](four-way-deterministic-aperiodic-wang-tile-set-exists.md)

## Expansion

The source builds sandwich tiles in layers. One layer carries the aperiodic Kari–Papasoglu hierarchy; the others encode a diagonal space–time diagram, identify free regions inside arbitrarily large hierarchical squares, force the blank initial configuration, and route simulated edge colors between those regions. A halting transition is undefined, so a halting computation blocks a plane tiling; an infinite computation supplies compatible finite simulations at every scale.

The proof spans Sections 2 and 3 and a chain of lemmas. This page remains a node until pages isolate the diagonal Turing-machine tiles, the deterministic recognition of free regions and the color-routing construction.

The proof of Theorem 4.7 in D'Angeli, Rodaro and Wächter says that the constructed tile set tiles exactly when the machine *halts*. That reverses the simulation: Lukkarila's construction tiles exactly when the blank-tape computation does **not** halt. The reversal does not affect the undecidability reduction.

## Sources

- Ville Lukkarila, "The 4-way deterministic tiling problem is undecidable", *Theoretical Computer Science* 410(16):1516–1533, 2009, doi:[10.1016/j.tcs.2008.12.006](https://doi.org/10.1016/j.tcs.2008.12.006): Theorem 3.1 and the construction in Sections 2–3.
- Ville Lukkarila, "On the Tiling Problem and Reversible Cellular Automata", TUCS Technical Report 788, 2006, <http://oldtucs.abo.fi/publications/attachment.php?fname=TR788.pdf>: proof detail only, not a settling source—the blank-tape polarity in Theorem 2.2 and its proof, and the six-layer construction in Sections 3.1–3.7. This prepublication report proves only simultaneous NE- and SW-determinism and ends by asking whether four-way deterministic tiling is undecidable; it does not settle the stronger statement above.
- Daniele D'Angeli, Emanuele Rodaro and Jan Philipp Wächter, "Automaton semigroups and groups: on the undecidability of problems related to freeness and finiteness", *Israel Journal of Mathematics* 237(1):15–52, 2020, doi:[10.1007/s11856-020-1972-5](https://doi.org/10.1007/s11856-020-1972-5); arXiv:1712.07408v3, proof of Theorem 4.7 on pp. 25–26, for the four-way deterministic layered construction and its aperiodic first layer, subject to the polarity correction above.
