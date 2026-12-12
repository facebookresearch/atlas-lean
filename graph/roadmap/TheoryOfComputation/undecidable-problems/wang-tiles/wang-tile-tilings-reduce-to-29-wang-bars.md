# Wang-tile tilings reduce to tilings by 29 Wang-bar types

Every nonempty finite Wang tile set can be transformed effectively into exactly $29$ Wang-bar types that tile the plane exactly when the original tiles do.

Let $T$ be a nonempty finite set of [Wang tiles](wang-tiles-and-valid-tilings.md), let $n = |T|$, and let $m$ be the total number of colors occurring on the four sides of its tiles. Yang and Zhang's construction computes a set $B(T)$ of exactly $29$ distinct [Wang-bar](wang-bars-and-the-tiling-problem-for-k-wang-bars.md) types such that

$$
T \text{ tiles the plane} \quad\Longleftrightarrow\quad B(T) \text{ tiles the plane}.
$$

Both tilings use translations only, without rotations or reflections, and require colors to agree along every shared unit edge. The $29$ counts permitted bar types, not the translated copies used in a tiling: the construction has one encoder type, seven types that assemble into a selector, one aligner type, four linker types, eight first-group filler types and eight second-group filler types. The set of colors occurring on the right sides of the bars in $B(T)$ is exactly $\{0,x,y,z\}$: each of the four colors occurs on at least one bar, and the set is independent of $T$. The same is true of the left sides. The bars' other colors and their lengths depend effectively on $T$; in particular the encoder has length $n(2m+1)$.

The source states the construction for an arbitrary finite tile set, but its displayed lengths and indexing use $n,m \ge 1$. The statement above therefore excludes the empty tile set. This corrected form is enough for the reduction: the empty set is a single, trivially negative instance, so decidability on all nonempty inputs would decide the unrestricted tiling problem as well.

## Depends on

- [Wang tiles and valid tilings](wang-tiles-and-valid-tilings.md)
- [Wang bars and the tiling problem for k Wang bars](wang-bars-and-the-tiling-problem-for-k-wang-bars.md)

## Expansion

This page remains not ready until the proof in Section 2 of the source is split into pages for:

- the exact colors and edge words of the six groups of $29$ bar types (Section 2.2);
- the forced occurrence of selectors and their neighboring encoders (Facts 1 and 2);
- the linkers forced by the selected encoding colors (Fact 3);
- the length and alignment arguments that make a linker join opposite arms for matching colors on facing sides of adjacent simulated tiles (Facts 4 and 5);
- the next selector forced at the other end of each linker, and the resulting global backbone (Fact 6 and the paragraph following it); and
- the filler patterns that extend a Wang tiling to a bar tiling, together with the converse extraction of a Wang tiling from the forced backbone (the final two paragraphs of Section 2.3).

## Sources

- C. Yang and Z. Zhang, "Undecidability of tiling the plane with a fixed number of Wang bars", *Journal of the Operations Research Society of China*, published online 2026, doi:10.1007/s40305-025-00666-0; numbering of arXiv:2404.04504v1: the reduction announced in Section 2.1, the $29$ bar types and their vertical-side colors in Section 2.2, Facts 1–6 plus the two directions of the equivalence in Section 2.3, and the sentence in the proof of Corollary 1 stating that the number of different colors on the east or west sides is four.
