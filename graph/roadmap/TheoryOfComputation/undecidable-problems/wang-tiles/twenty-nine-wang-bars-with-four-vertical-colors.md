# Twenty-nine Wang bars with four colors on their vertical sides

The [tiling problem for 29 Wang bars](the-tiling-problem-for-29-wang-bars-is-undecidab.md) is undecidable already for sets of bars whose east sides carry four different colors, as do their west sides.

**Theorem.** There is no algorithm which, given a set of $29$ [Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md) whose east sides carry exactly four different colors, and whose west sides carry exactly four different colors, decides whether the set tiles the plane.

The bars the source builds from a set of Wang tiles have this form: the east sides carry the four colors it writes $x$, $y$, $z$ and $0$, and so do the west sides, while the lengths of the bars and the colors on their horizontal sides grow with the Wang tile set.

## Depends on

- [Wang bars and the tiling problem for k Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](the-tiling-problem-is-undecidable.md)

## Sources

- C. Yang and Z. Zhang, "Undecidability of tiling the plane with a fixed number of Wang bars", *Journal of the Operations Research Society of China*, published online 2026, doi:[10.1007/s40305-025-00666-0](https://doi.org/10.1007/s40305-025-00666-0); read in arXiv:2404.04504v1, whose published numbering and text were not checked: Theorem 4 with the construction of Section 2.2, and the proof of Corollary 1, which restates that the east and west sides of those bars carry the four colors $x$, $y$, $z$ and $0$.
