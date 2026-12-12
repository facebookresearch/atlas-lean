# From k Wang bars to Wang tiles of color deficiency k − 1

Tiling with a set of $k$ [Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md) reduces to tiling with a set of [Wang tiles](wang-tiles-and-valid-tilings.md) whose color deficiency is at most $k - 1$.

For a finite set $T$ of Wang tiles, let $n(T) = |T|$ and let $c(T)$ be the maximum, over the four sides, of the number of different colors the tiles of $T$ carry on that side; the *color deficiency* of $T$ is $cd(T) = n(T) - c(T)$, which is nonnegative.

**Theorem.** Tileability with $k$ Wang bars is many-one reducible to tileability with sets of Wang tiles of color deficiency at most $k - 1$: every set $B$ of $k$ Wang bars can be transformed into a set $T$ of Wang tiles with $cd(T) \le k - 1$ such that $B$ tiles the plane if and only if $T$ tiles the plane.

Consequently, if the tiling problem for $k$ Wang bars is undecidable, then so is the tiling problem for sets of Wang tiles of color deficiency $k - 1$.

## Depends on

- [Wang bars and the tiling problem for k Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md)
- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Sources

- E. Jeandel and N. Rolin, "Fixed parameter undecidability for Wang tilesets", in *Proceedings of AUTOMATA 2012 and JAC 2012*, Electronic Proceedings in Theoretical Computer Science 90, pp. 69–85, 2012, doi:[10.4204/EPTCS.90.6](https://doi.org/10.4204/EPTCS.90.6); read in arXiv:1208.2769v1, Theorem 2.1 (the reduction, with "parameter" for the color deficiency).
- C. Yang and Z. Zhang, "Undecidability of tiling the plane with a fixed number of Wang bars", *Journal of the Operations Research Society of China*, published online 2026, doi:[10.1007/s40305-025-00666-0](https://doi.org/10.1007/s40305-025-00666-0); read in arXiv:2404.04504v1, Definition 2 (color deficiency) and Theorem 3, which states the consequence above and credits it to Jeandel and Rolin.
