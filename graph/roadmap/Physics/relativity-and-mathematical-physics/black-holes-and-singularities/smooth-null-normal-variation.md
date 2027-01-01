# Smooth variations of null normals

The local construction needed for a focal point starts with a spacelike embedding
$\iota:S\to M$, a point $p\in S$ and a future null normal $k$ at $\iota(p)$.
The [normal extension](is-normal-extension.md) condition asks for differentiability
at $\iota(p)$ and normality along the surface near $p$. It does not require smoothness
or nullness throughout that neighbourhood.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Spacelike immersions](is-spacelike-immersion.md)
- [Normal vectors](is-normal-at.md)
- [Future null vectors](../lorentzian-geometry-and-causal-structure/is-future-null.md)
- [Geodesic velocity curves](../lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)

## Proof depends on

- [Normal extensions](is-normal-extension.md)

## Expansion

For a smooth surface of codimension two in a smooth time-oriented Lorentzian
$n$-manifold, $n\ge 3$, separate two construction problems:

1. Extend $k$ along $S$ to a smooth local field $K$ with $K(p)=k$. Require $K(y)$ to
   be future null and orthogonal to $d\iota_y(T_yS)$ at **every** nearby $y$.
   Compare this with the pointwise extension test by extending the field off the
   surface near $\iota(p)$ and checking that test separately.
2. Construct a smooth variation $F(y,\lambda)$ through affinely parametrized null
   geodesics with $F(y,0)=\iota(y)$ and $\partial_\lambda F(y,0)=K(y)$. Establish a
   common parameter interval near the chosen initial data for each compact segment
   of the central geodesic used in the variation.

## Sources

- Pointwise extension conditions: ATLAS, `Lorentzian.Spacetime.IsNormalExtension` and `IsNormalAt` in `MathlibExt.Geometry.Manifold.Lorentzian.TrappedSurface`.
- Initial velocity and geodesic equation: ATLAS, `Lorentzian.Spacetime.IsFutureNull` and `Lorentzian.Spacetime.IsGeodesicVelocityCurveOn`.
