# Squared distance along a convex surface geodesic

Let $K\subset\mathbb R^3$ be a convex body with smooth boundary, $p$ an interior point and $c:[0,\ell]\to\partial K$ a smooth unit-speed curve with $\ell>0$ whose acceleration is normal to $\partial K$ at each point of the curve. Write $N(s)$ for the outward unit normal at $c(s)$, $k(s)=\|c''(s)\|$ and $h_p(s)=\langle c(s)-p,N(s)\rangle$ for the distance from $p$ to the supporting tangent plane.

The squared Euclidean distance $q(s)=\|c(s)-p\|^2$ satisfies

$$q''(s)=2-2k(s)h_p(s)\le 2.$$

Use one-sided derivatives at the ends. Neither strict convexity nor minimization along the whole arc is required.

## Depends on

- [Convex bodies in $\mathbb{R}^n$](../convex-bodies/hyperplane-sections/hyperplane-slicing-problem/is-convex-body.md)
- [Testing acceleration in the tangent plane](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/embedded-surface-geodesics/tangent-acceleration.md)
- [Orienting a smooth surface in three-space](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/orientation-of-an-embedded-surface.md)
- [Curvature of a space curve](../../differential-geometry/curves-and-surfaces/plane-and-space-curves/f-ry-milnor-theorem/curvature.md)

## Proof depends on

- [Comparing the bending of sheets in one-sided contact](../../differential-geometry/curves-and-surfaces/surfaces-and-hypersurfaces/curvature-of-hypersurfaces/support-comparison.md)
- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md): a supporting plane at a boundary point.
- [Fermat's theorem at a local maximum](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-rule.md): this plane is the tangent plane.
- [Strict second-derivative test, minimum version](../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/is-strict-local-min-of-deriv-deriv-pos.md): the sign of the normal acceleration.
- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md)

## Sources

- A. Petrunin and S. Zamora Barrera, [*What is differential geometry? Curves and surfaces*](https://arxiv.org/pdf/2012.11814v7), third printing, arXiv:2012.11814v7 (2025), §15A, p. 123, for the normal-acceleration definition of a geodesic; §3B, p. 29, Exercise 15.22, p. 131, and its semisolution, p. 201, for the squared distance calculation with inward normal; Lemma A.18, p. 179, for support at a boundary point.
- F. Paulin, [*Introduction topologique à la géométrie*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), M1, 2025–26, PDF dated 23 April 2026, §8.6, Theorem 8.16, pp. 346–350, for normal acceleration of piecewise $C^1$ locally shortest paths parametrized by arclength.
