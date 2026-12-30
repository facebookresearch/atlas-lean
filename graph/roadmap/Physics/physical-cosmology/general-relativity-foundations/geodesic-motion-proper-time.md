# Proper time and freely falling test particles

A smooth future-directed timelike curve, parametrized by proper time, is stationary for proper time under endpoint-fixed timelike variations exactly when its four-velocity is parallel along the curve.

Work on a smooth time-oriented spacetime of signature $(-,+,+,+)$ with $c=1$. Let $\gamma:[a,b]\to M$ be smooth with $a<b$ and $g(U,U)=-1$ for $U=\dot\gamma$. For any smooth variation through timelike curves with the same endpoints, let $V$ be its variation field. At the given curve the first variation of $\int_a^b\sqrt{-g(\dot\gamma,\dot\gamma)}\,ds$ equals $\int_a^b g(V,\nabla_U U)\,ds$. It vanishes for every such variation if and only if $\nabla_U U=0$.

Stationarity does not imply a global maximum of elapsed proper time. The null case has no proper-time parametrization and is not covered.

Write $F(t,s)$ for the variation, with $F(0,s)=\gamma(s)$ and $V(s)=\partial_t F(0,s)$. Only the central curve must have unit speed in $s$.

## Depends on

- [Spacetime](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/spacetime.md) — the time orientation, Lorentzian metric and Levi-Civita connection $\nabla$ (torsion-free and metric-compatible).
- [Covariant derivative on a vector bundle](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/covariant-derivative/covariant-derivative-on-a-vector-bundle.md) — the connection laws for sections of $TM$.
- [Timelike vectors](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/is-timelike.md) — the velocity condition on each varied curve.
- [Future-directed timelike vectors](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/is-future-timelike.md) — the choice of time cone for $U$.
- [Geodesic velocity curves](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md) — the weak geodesic condition on $[a,b]$ in terms of pairings with vector fields.

## Proof depends on

- [The bracket criterion for zero torsion](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-free-bracket-criterion.md) — the bracket identity for vector fields on $M$.
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md) — differentiation in $t$ of the proper-time integral.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) — the endpoint term for $g(V,U)$.
- [A smooth compactly supported cutoff](../../../Analysis/calculus-in-normed-spaces/smooth-maps/bumps-supported-in-a-prescribed-neighbourhood/a-smooth-compactly-supported-cutoff.md) — nonnegative test functions supported near any interior parameter.
- [Nondegeneracy of the Lorentzian metric](../../relativity-and-mathematical-physics/lorentzian-geometry-and-causal-structure/nondegenerate.md) — detection of a nonzero acceleration by a tangent vector pairing.

## Expansion

- The pullback connection along $F$ and its metric product rule.
- The interchange identity $\nabla_t\partial_s F=\nabla_s\partial_t F$ for the pullback connection.
- Existence of a smooth endpoint-fixed timelike variation with prescribed smooth field $V$ along $\gamma$ when $V$ has compact support in an open interval $J\subset(a,b)$ with $\gamma(J)$ in one chart.

## Sources

- David Tong, *General Relativity*, [chapter 1](https://www.damtp.cam.ac.uk/user/tong/gr/grhtml/S1.html), University of Cambridge lecture notes.
- Leonard Susskind and André Cabannes, [*General Relativity: The Theoretical Minimum*](https://www.hachettebookgroup.com/titles/leonard-susskind/general-relativity/9781541601789/), Basic Books, 2023.
