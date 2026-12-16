# Parallel transport around a loop with corners

Let a closed, piecewise smooth path on a smooth oriented embedded surface in Euclidean three-space consist of finitely many regular arcs traversed at unit speed. Assume no joint, including the one at the base point $p$, has opposite one-sided tangents. Let $B\in\mathbb R$ be its total signed geodesic curvature, and $J_p$ the positive quarter-turn of $T_pS$. For any parallel tangent field $E$ on the interval of traversal $[a,b]$,

$$E(b)=\cos B\,E(a)-\sin B\,J_pE(a).$$

Consequently transport from $p$ back to $p$ is rotation through $-B$ in the oriented plane. It determines $B$ **only modulo $2\pi$**, not as a real number.

To see the sign, first take a unit field. Measure the tangent angle from $(E,JE)$. On each smooth arc the lifted angle is continuous up to its ends and its interior derivative is the continuous function $k_g$. The fundamental theorem of calculus gives the lifted change as the integral of $k_g$; it needs no two-sided derivative at a joint. At each internal joint the frame is continuous, so continue the lift by adding the signed turn from the incoming tangent to the outgoing tangent. Finally add the last-to-first turn **in the ending frame at $p$**. The resulting tangent is the initial outgoing tangent; its angle relative to the ending frame is its angle relative to the starting frame plus $B$. The ending frame must therefore be rotated by $-B$ modulo a full turn. For an arbitrary parallel field, $\frac d{ds}\langle E,E\rangle=2\langle E,E'\rangle=0$ on each arc and its norm is continuous at the joints. A nonzero field can thus be normalised throughout; the zero field satisfies the identity as well.

## Depends on

- [Orientation and positive quarter-turn of the tangent plane](../orientation-of-an-embedded-surface.md)
- [Real total turn of a cyclic chain](total-signed-geodesic-curvature.md)
- [Parallel tangent field along the traversal](parallel-tangent-field.md)

## Proof depends on

- [Tangent angle change in a parallel frame](turn-on-a-smooth-arc.md)

## Sources

- Petrunin and Zamora Barrera, *What is differential geometry?: curves and surfaces*, [v7, Proposition 16.6, pp. 138–139; for existence and uniqueness of the field for each initial vector, Proposition 16.2, pp. 134–135](https://arxiv.org/pdf/2012.11814v7#page=138).
- [Mathlib, `MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/FundThmCalculus.lean#L1137-L1144).
