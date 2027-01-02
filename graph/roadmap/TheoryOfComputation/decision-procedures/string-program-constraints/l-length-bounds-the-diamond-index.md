# The l-length bounds the diamond index

The diamond index of the dependency graph of a replaceAll-only formula is at most its l-length.

Let $C$ be a replaceAll-only formula of [straight-line replaceAll constraints](straight-line-replaceall-constraints.md) whose patterns are regular expressions, with dependency graph $G_C$. Then its [diamond index and l-length](diamond-index-and-l-length.md) satisfy

$$
\mathrm{Idx}(G_C) \le \mathrm{Len}(G_C).
$$

## Depends on

- [Straight-line replaceAll constraints](straight-line-replaceall-constraints.md)
- [Diamond index and l-length of a replaceAll dependency graph](diamond-index-and-l-length.md)

## Proof depends on

None.

## Sources

- T. Chen, Y. Chen, M. Hague, A. W. Lin and Z. Wu, "What is decidable about string constraints with the ReplaceAll function", Proceedings of the ACM on Programming Languages 2 (POPL), Article 3, 2018, doi:[10.1145/3158091](https://doi.org/10.1145/3158091); full version arXiv:1711.03363v1, <https://arxiv.org/abs/1711.03363v1>: Section 4, the paragraph after Definition 4.4. The reason is that every diamond contains an l-edge: its two paths leave its source by different edges, and a vertex has at most one l-edge and one r-edge.
