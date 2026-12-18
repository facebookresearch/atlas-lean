# Regular shrinking to a point

For $n\ge1$, a sequence of Lebesgue-measurable sets $A_i\subseteq\mathbb R^n$ **shrinks regularly** to $x$ if there are radii $r_i>0$ tending to zero and one finite constant $C>0$ such that for every $i$,

$$
A_i\subseteq B(x,r_i),\qquad |B(x,r_i)|\le C|A_i|.
$$

Here $B(x,r_i)$ is an open Euclidean ball and the bars denote Lebesgue measure. The sets need not contain $x$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): all enclosing balls are open Euclidean balls centered at the specified point.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): volume means ordinary Lebesgue measure in Euclidean coordinates.
- [σ-algebra](../../../measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/measurable-space.md): the sets in the sequence are Lebesgue measurable.

## Sources

- Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=53), Department of Mathematics, Aalto University, 2026, §2.3, Definition 2.29, printed p. 50, including the observation that membership of the limiting point is not required.
