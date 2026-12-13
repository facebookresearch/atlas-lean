# A fixed origin-constrained quadrant tiling problem is undecidable

Some fixed choice of colors and forbidden adjacent pairs makes origin-constrained infinite tiling undecidable when only the prescribed prefix is input.

**Theorem.** There are a finite set of colors $C$ and fixed forbidden-pair sets $H, V \subseteq C \times C$ such that no algorithm decides, from a finite nonempty sequence $c_0, \ldots, c_n$ in $C$, whether it has a solution to the [origin-constrained infinite tiling problem](origin-constrained-quadrant-tiling.md).

## Expansion

This page becomes ready once a source that settles it is cited. The source below states the result and credits it to Börger, Grädel and Gurevich, *The Classical Decision Problem* (Springer, 1997), without a locator.

- Settling source: a refereed or curated source, cited with a locator, that proves undecidability for one fixed set of colors and fixed forbidden-pair sets with the prefix as the only input, such as the theorem of Börger, Grädel and Gurevich that the source credits. If that theorem prescribes a prefix of the first row rather than the first column, the page also needs the transposition of the quadrant, which exchanges the roles of $H$ and $V$.
- Proof route: the colors and pairs simulate one fixed machine with an undecidable halting set, linked below, with the machine's input written along the prefix, so that the prefixes with a solution are the inputs on which the machine never halts.

## Depends on

- [Origin-constrained infinite tiling of the quadrant](origin-constrained-quadrant-tiling.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Some multi-stack machine has an undecidable halting set](../../../computability/halting-problem-and-rice-s-theorem/exists-not-tm2-decidable-tm2-halts-on.md)

## Sources

- Antoine Amarilli, Michael Benedikt, Pierre Bourhis and Michael Vanden Boom, "Query answering with transitive and linear-ordered data", *Journal of Artificial Intelligence Research* 63 (2018), pp. 191–264, doi:[10.1613/jair.1.11240](https://doi.org/10.1613/jair.1.11240): Section 6, p. 229, which states this fixed-system undecidability and credits it to Börger, Grädel and Gurevich (1997).
