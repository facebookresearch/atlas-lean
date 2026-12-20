# Tiling with 29 Wang-bar types is undecidable

No algorithm decides whether an input set of exactly $29$ Wang-bar types tiles the plane.

For a finite set $B$ of exactly $29$ [Wang-bar](wang-bars-and-the-tiling-problem-for-k-wang-bars.md) types, each type may be used in arbitrarily many translated copies, without rotation or reflection. The bars' lengths and edge colors are part of the input; $29$ counts the distinct permitted types, not the copies placed in a tiling.

**Theorem.** The decision problem that asks whether such a set $B$ tiles the plane without overlaps or gaps and with matching colors on every shared unit edge is undecidable.

The result is an upper bound, not a sharpness claim. The source establishes no corresponding undecidability theorem for a fixed count below $29$ and ends by asking whether the parameter can be reduced further.

## Depends on

- [Wang bars and the tiling problem for k Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Wang-tile tilings reduce to tilings by 29 Wang-bar types](wang-tile-tilings-reduce-to-29-wang-bars.md)
- [The tiling problem is undecidable](the-tiling-problem-is-undecidable.md)

## Sources

- C. Yang and Z. Zhang, "Undecidability of tiling the plane with a fixed number of Wang bars", *Journal of the Operations Research Society of China*, published online 2026, doi:10.1007/s40305-025-00666-0; Theorem 4 of arXiv:2404.04504v1, with the reduction set up in Section 2.1 and concluded in the final paragraph of Section 2.3; the question of lowering the fixed number is in Section 3.
