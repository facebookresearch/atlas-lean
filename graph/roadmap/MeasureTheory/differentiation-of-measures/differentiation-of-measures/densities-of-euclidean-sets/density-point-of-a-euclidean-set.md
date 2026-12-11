# Density point of a Euclidean set

Let $A\subseteq\mathbb R^n$, $n\ge1$, be any set and let $x\in\mathbb R^n$. Write $m^*$ for Lebesgue outer measure. For $r>0$, the fraction of the open ball $B(x,r)$ occupied by $A$, measured using outer measure, is

$$
q_A(x,r)=\frac{m^*(A\cap B(x,r))}{m^*(B(x,r))}.
$$

The point $x$ is a **density point** of $A$ if $\lim_{r\downarrow0}q_A(x,r)=1$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Metric outer measure](../../../geometric-measure-theory/hausdorff-measure/metric-outer-measure/is-metric.md)

## Sources

- Juha Kinnunen, *Real Analysis*, Aalto University, 2026, [§2.5, Definition 2.36, p. 53](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=56) (density one), [§1.1, Example 1.3, p. 2](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=5) (outer-measure notation) and [§2.1, p. 33](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=36) (open balls).
