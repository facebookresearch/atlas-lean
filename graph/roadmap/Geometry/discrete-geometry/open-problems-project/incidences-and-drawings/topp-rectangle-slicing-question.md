# How many axis-parallel lines are needed to slice rectangles?

TOPP 74 asks for the least number of horizontal and vertical lines guaranteed to slice a collection of axis-parallel rectangles with no $m$ pairwise independent members. Its informal statement does not specify what happens when a line touches only a boundary.

**Finite-family, interior-slicing formulation.** Fix a positive integer $m$. Consider every finite family of closed rectangles $R=[a,b]\times[c,d]$ in the plane, each of positive width and height ($a<b$ and $c<d$), with no $m$ pairwise independent members. What is the least nonnegative integer $f(m)$ such that each such family admits at most $f(m)$ horizontal or vertical lines in total that slice all its members? A line *slices* $R$ if it meets $(a,b)\times(c,d)$, its planar interior. The lines may depend on the family; the guarantee depends only on $m$.

The [closed-rectangle piercing bound](closed-rectangle-line-piercing-bound.md) answers a different question: it gives an upper bound of $2(m-1)$ when contact with the boundary counts, even for degenerate rectangles. That bound alone does not give the same guarantee for interior slicing.

## Depends on

- [Independence of axis-parallel rectangles](rectangle-projection-independence.md).
- [Horizontal and vertical line piercing](axis-parallel-line-piercing.md), for the boundary-contact convention in the comparison.

## Proof depends on

None; this is a question, not a proposed value for $f(m)$.

## Sources

- [The Open Problems Project, problem 74, “Slicing Axes-Parallel Rectangles”](https://topp.openproblem.net/p74), statement attributed to V. Vatter (June 2009), entry revised May 3, 2012.
- V. Vatter, [*An Erdős–Hajnal analogue for permutation classes*](https://dmtcs.episciences.org/1417/pdf#page=4), *Discrete Mathematics & Theoretical Computer Science* **18**(2) (2016), p. 4, Corollary 4 and the preceding paragraph: the collection is finite, and slicing means intersecting the interior rather than merely meeting a projection endpoint.
