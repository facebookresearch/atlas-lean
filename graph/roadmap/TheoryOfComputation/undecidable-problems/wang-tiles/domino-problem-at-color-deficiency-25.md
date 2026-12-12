# The domino problem is undecidable for Wang tile sets of color deficiency 25

No algorithm decides whether a given set of [Wang tiles](wang-tiles-and-valid-tilings.md) of color deficiency $25$ tiles the plane.

For a finite set $T$ of Wang tiles, let $n(T) = |T|$ and let $c(T)$ be the maximum, over the four sides, of the number of different colors the tiles of $T$ carry on that side; the *color deficiency* of $T$ is $cd(T) = n(T) - c(T)$, which is nonnegative. It is the quantity the folder's [parameter $n - c$](domino-problem-for-tile-sets-of-parameter-43.md) page calls the parameter, and this improves that page's bound of $43$.

**Corollary.** Tiling the plane with a set of Wang tiles of color deficiency $25$ is undecidable.

The color deficiency is fixed while the number of tiles and the number of colors both grow. Fixing the number of tiles alone, or the number of colors alone, leaves only finitely many instances, which is why the source's predecessors introduced this parameter.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Twenty-nine Wang bars with four colors on their vertical sides](twenty-nine-wang-bars-with-four-vertical-colors.md)
- [From k Wang bars to Wang tiles of color deficiency at most k − 1](transfer-from-wang-bars-to-wang-tiles.md)

## Sources

- C. Yang and Z. Zhang, "Undecidability of tiling the plane with a fixed number of Wang bars", *Journal of the Operations Research Society of China*, published online 2026, doi:[10.1007/s40305-025-00666-0](https://doi.org/10.1007/s40305-025-00666-0); read in arXiv:2404.04504v1, whose published numbering and text were not checked: Definition 2 (color deficiency) and Corollary 1 with its proof, which cuts the $29$ bars of its Theorem 4 into tiles, counts the four colors they carry on their east and west sides to get $cd(T) \le 25$, and pads to exactly $25$.
- E. Jeandel and N. Rolin, "Fixed parameter undecidability for Wang tilesets", in *Proceedings of AUTOMATA 2012 and JAC 2012*, Electronic Proceedings in Theoretical Computer Science 90, pp. 69–85, 2012, doi:[10.4204/EPTCS.90.6](https://doi.org/10.4204/EPTCS.90.6); read in arXiv:1208.2769v1, Theorem 1.2, the color deficiency $43$ this improves.
