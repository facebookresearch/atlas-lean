# How many axis-parallel lines are needed to slice rectangles?

**Question as posed (TOPP 74).** Let $m$ be a positive integer. Among collections of axis-parallel rectangles in the plane containing no $m$ pairwise independent rectangles, what is the least number $f(m)$ of horizontal and vertical lines that is guaranteed to slice every rectangle? The lines may be chosen for the collection; the guarantee must depend only on $m$.

The [closed-rectangle piercing bound](closed-rectangle-line-piercing-bound.md) gives an upper bound of $2(m-1)$ for finite families when contact with the boundary counts. That statement gives neither a matching lower bound nor the same bound for lines required to cross interiors.

## Depends on

- [Independence of axis-parallel rectangles](rectangle-projection-independence.md).
- [Horizontal and vertical line piercing](axis-parallel-line-piercing.md), for the boundary-contact convention in the comparison.

## Proof depends on

None; this is the question as posed, not a proposed value for $f(m)$.

## Sources

- [The Open Problems Project, problem 74, “Slicing Axes-Parallel Rectangles”](https://topp.openproblem.net/p74), statement attributed to V. Vatter (June 2009), entry revised May 3, 2012.
- V. Vatter, [*An Erdős–Hajnal analogue for permutation classes*](https://doi.org/10.46298/dmtcs.1328), pp. 3–4, the distinction between meeting a closed interval and slicing a rectangle's interior before Corollary 4.
