# A four-way deterministic aperiodic Wang tile set exists

There is a finite [four-way deterministic Wang tile set](four-way-deterministic-wang-tile-sets.md) $T$ that admits a valid tiling $f:\mathbb Z^2\to T$, while no valid tiling by $T$ has a nonzero period vector: for every valid $g:\mathbb Z^2\to T$ and every nonzero $v\in\mathbb Z^2$, some $x\in\mathbb Z^2$ satisfies $g(x+v)\ne g(x)$.

Here a single nonzero translation is already a period. This is stronger for an individual tiling than the two-nonparallel-period convention on the linked Wang-tile page.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Four-way deterministic Wang tile sets](four-way-deterministic-wang-tile-sets.md)

## Expansion

Kari and Papasoglu refine Robinson's hierarchical Wang tiles so that every pair of adjacent edge colors determines a tile, while a tile homomorphism preserves the nested-square structure that rules out periods. The proof occupies the whole article and a chain of construction lemmas. This page remains a node until pages state that deterministic refinement, the homomorphism to Robinson's tiles and the resulting absence of a nonzero period; it therefore has no empty `Proof depends on` section.

## Sources

- Jarkko Kari and Panagiotis Papasoglu, "Deterministic Aperiodic Tile Sets", *Geometric and Functional Analysis* 9(2):353–369, 1999, doi:[10.1007/s000390050090](https://doi.org/10.1007/s000390050090): the abstract, which states the construction of an aperiodic set and defines its strong determinism as unique determination by any two adjacent edges.
- Ville Lukkarila, "The 4-way deterministic tiling problem is undecidable", *Theoretical Computer Science* 410(16):1516–1533, 2009, doi:[10.1016/j.tcs.2008.12.006](https://doi.org/10.1016/j.tcs.2008.12.006): the Kari–Papasoglu scaffold used in Section 3.
