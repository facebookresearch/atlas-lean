# A line piercing bound for closed rectangles

Let $m\ge 1$ be an integer and $\mathcal R$ a finite family of closed axis-parallel rectangles in the plane. If $\mathcal R$ contains no $m$ pairwise independent members, then at most $2(m-1)$ lines, each horizontal or vertical, suffice to meet every rectangle. This is a total over both directions. Touching a boundary counts, so the statement includes rectangles of zero width or height, even a single point. For $m=1$ the hypothesis forces the family to be empty, so no lines are needed.

## Depends on

- [Independence of axis-parallel rectangles](rectangle-projection-independence.md).
- [Horizontal and vertical line piercing](axis-parallel-line-piercing.md).

## Proof depends on

- [The rectangle–2-interval correspondence](rectangle-two-interval-correspondence.md) identifies the packing number of the encoded family with the largest independent subfamily of rectangles, and its transversal number with the least number of piercing lines.
- [Tardos’s transversal bound](separated-two-interval-transversal-bound.md) gives at most twice that packing number. Since no $m$ rectangles are pairwise independent, the packing number is at most $m-1$.

## Sources

- T. Kaiser, [*Transversals of d-Intervals*](https://doi.org/10.1007/PL00009315), *Discrete & Computational Geometry* **18** (1997), Theorems 1.1 and 1.4, pp. 196–197, for the nonhomogeneous case $d=2$.
- V. Vatter, [*An Erdős–Hajnal analogue for permutation classes*](https://doi.org/10.46298/dmtcs.1328), pp. 3–4, the rectangle projection construction and the $2\nu$ transversal in the paragraph before Corollary 4. The corollary itself concerns the stricter requirement of slicing interiors.
