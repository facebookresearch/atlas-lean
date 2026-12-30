# Null normals, expansion and focal points in codimension two

The trapping hypothesis of the [Penrose theorem](penrose-singularity-theorem.md)
concerns a compact spacelike submanifold $S$ of dimension $n-2$ without boundary in
an $n$-dimensional spacetime, $n\ge 3$. The [closed trapped surface](is-closed-trapped-surface.md)
predicate uses a **two-dimensional** domain and the [expansion on a pair](expansion-on-pair.md).
The geometric task is to treat codimension two without fixing $n=4$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Spacelike immersions](is-spacelike-immersion.md)
- [Normal vectors](is-normal-at.md)
- [Future null vectors](../lorentzian-geometry-and-causal-structure/is-future-null.md)
- [Smooth variations of null normals](smooth-null-normal-variation.md)

## Proof depends on

None.

## Expansion

- Construct the space $B$ of pairs $(p,k)$ consisting of a point of $S$ and one
  smoothly normalized velocity on a future null normal ray there. Treat the two
  directions locally rather than assuming a global labelling. Check the normalization
  $g(k,T)=-1$ for a smooth future timelike field $T$ and metric $g$.
- For each choice of affine scale, construct the transverse area density $A$ along
  the variation and relate its initial logarithmic derivative $A'(0)/A(0)$ to the expansion.
  Track positive rescaling of the initial velocity $k$ and recover the two-dimensional
  trace when $n=4$.
- Establish the focal point criterion needed for focusing. Compare vanishing of
  transverse area with a drop of the rank of the normal geodesic map below $n-1$,
  varying both the initial point and the affine parameter. Distinguish this from the
  meeting of two different geodesics.

## Sources

- Dimension and trace conventions: ATLAS, `Lorentzian.Spacetime.IsClosedTrappedSurface`, `IsFutureTrappedAt` and `expansionOnPair` in `MathlibExt.Geometry.Manifold.Lorentzian.TrappedSurface`.
- Background for the expansion and trapping conditions: E. Witten, *Light rays, singularities, and all that*, Reviews of Modern Physics 92 (2020), 045004, arXiv:1901.03928v6, §§5.4–5.6 (not read; unverified).
