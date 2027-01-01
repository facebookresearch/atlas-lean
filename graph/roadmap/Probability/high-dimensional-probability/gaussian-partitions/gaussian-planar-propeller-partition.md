# The three closed propeller sectors and the Gaussian partition condition

The statement that, for all integers $d\ge2$ and $k\ge3$, writing $u=x_1$ and $v=x_2$ for $x\in\mathbb R^d$, the following $k$ measurable cells form a partition almost everywhere with respect to the standard Gaussian measure $\gamma_d$:

- $A_0=\{x: |v|\le\sqrt3\,u\}$;
- $A_1=\{x: v\ge0,\ v\ge\sqrt3\,u\}$;
- $A_2=\{x: v\le0,\ -v\ge\sqrt3\,u\}$;
- $A_i=\varnothing$ for $3\le i<k$.

All three nonempty cells contain their boundary rays. The statement is that almost every point belongs to exactly one cell, not that the closed cells are disjoint everywhere.

## Depends on

- [First moments of Gaussian partitions](gaussian-partition-moment.md).

## Proof

These are inverse images of closed subsets of the plane under coordinate projection, or empty sets. The three planar sectors have opening $2\pi/3$, cover the plane, and are disjoint off their three boundary rays. The projection onto the first two coordinates has the standard planar Gaussian law, which has a density and gives the union of the rays measure zero. The other coordinates are unrestricted.

## Sources

- OpenAI, [*The Gaussian propeller bound in every dimension*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Gaussian-Propeller-Bound-in-Every-Dimension-September-24-2026/main.pdf) (24 September 2026), Theorem 1.1. The source is an unrefereed preprint.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
