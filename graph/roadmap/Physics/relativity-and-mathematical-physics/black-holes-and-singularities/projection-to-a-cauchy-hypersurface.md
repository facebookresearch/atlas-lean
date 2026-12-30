# Timelike projection onto a Cauchy hypersurface

The projection problem in the [Penrose argument](penrose-singularity-theorem.md)
is to compare the future boundary $H=\partial J^+(S)$ of the trapped surface $S$
with the given Cauchy hypersurface $C$. The [Cauchy condition](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)
tests whether every inextendible piecewise smooth future-directed timelike curve
meets $C$ at exactly one parameter value. It does not assume a smooth embedding of $C$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)
- [Future timelike vectors](../lorentzian-geometry-and-causal-structure/is-future-timelike.md)
- [Inextendible curves](../lorentzian-geometry-and-causal-structure/is-inextendible-curve.md)
- [Chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)

## Proof depends on

- [Geroch–Bernal–Sánchez splitting](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md)
- [Structure of the future boundary](null-generators-of-the-future-boundary.md)
- [Compactness of the future boundary](compact-future-boundary.md)
- [Invariance of domain for charted spaces](../../../Topology/general-topology/invariance-of-domain/invariance-of-domain-charted-space.md)
- [Compact subsets of Hausdorff spaces are closed](../../../Topology/general-topology/hausdorff-separation/compact-in-hausdorff-closed.md)

## Expansion

Separate the geometric and topological steps of the contradiction:

1. In a splitting $M\cong\mathbb R\times\Sigma$ of the connected spacetime $M$,
   verify that each line with fixed spatial coordinate is timelike and inextendible.
   Construct the map from $\Sigma$ to $C$ by taking the intersection with each line.
   Prove continuity of this intersection map for the given $C$; do not identify $C$
   with a prescribed smooth slice.
2. For the nonempty compact achronal boundary $H$, show that spatial projection
   $H\to\Sigma$ is continuous and injective. Check the equal dimensions and the
   boundaryless charts needed for invariance of domain.
3. Establish that the image is open and closed in the connected spatial factor
   $\Sigma$, hence covers it. Transfer compactness to $C$ via the intersection map
   to contradict the noncompactness hypothesis.

## Sources

- Curve test only: ATLAS, `Lorentzian.Spacetime.IsCauchyHypersurface` in `MathlibExt.Geometry.Manifold.Lorentzian.Causal`.
- Open image step only: ATLAS, `MathlibExt.Geometry.Manifold.InvarianceOfDomainWanted.invarianceOfDomain_chartedSpace`.
- Closed and open image argument: Mathlib, `IsCompact.isClosed` in `Mathlib.Topology.Separation.Hausdorff` and `IsClopen.eq_univ` in `Mathlib.Topology.Connected.Clopen`.
- Background to the Penrose argument: R. Penrose, *Gravitational collapse and space-time singularities*, Physical Review Letters 14 (1965), pp. 57–59 (not read; unverified).
- E. Witten, *Light rays, singularities, and all that*, Reviews of Modern Physics 92 (2020), 045004, arXiv:1901.03928v6, §5.6 (not read; unverified).
