# Penrose singularity theorem

Let $(M,g)$ be a connected smooth time-oriented Lorentzian manifold of dimension
$n\ge 3$. Assume that:

1. $M$ has a noncompact Cauchy hypersurface.
2. The null convergence condition holds: $\operatorname{Ric}(k,k)\ge 0$ for every null tangent vector $k$.
3. There is a closed trapped surface $S$ in $M$: a nonempty compact smooth embedded spacelike submanifold of codimension two without boundary, with strictly negative expansion in both future null normal directions at every point.

Then $M$ is **future null geodesically incomplete**: some future-directed null geodesic
cannot be continued to arbitrarily large values of its affine parameter.

More precisely, take any smooth normalization of the future null normals along $S$.
Start the affine parameter at zero on $S$ with those initial velocities, and let
$\theta_+$ and $\theta_-$ be the corresponding initial expansions (logarithmic rates
of change of transverse area). There is a constant $w>0$ with $\theta_+<-w$ and
$\theta_-<-w$ everywhere on $S$. For every such $w$, at least one of these orthogonal
null geodesics cannot be extended beyond affine parameter $(n-2)/w$.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Cauchy hypersurfaces](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md)
- [Null normals, expansion and trapping in codimension two](null-normal-geometry.md)
- [Geodesic velocity curves](../lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)
- [Future null geodesic incompleteness](../lorentzian-geometry-and-causal-structure/is-future-null-geodesically-incomplete.md)

## Proof depends on

- [Geroch–Bernal–Sánchez splitting](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md)
- [Null generators of the boundary of the causal future](null-generators-of-the-future-boundary.md)
- [Compactness of the future boundary in the Penrose argument](compact-future-boundary.md)
- [Timelike projection onto a Cauchy hypersurface](projection-to-a-cauchy-hypersurface.md)

## Sources

- Cauchy condition, curvature hypothesis and qualitative conclusion, respectively: ATLAS, `Lorentzian.Spacetime.IsCauchyHypersurface`, `Lorentzian.Spacetime.NullConvergence` and `Lorentzian.Spacetime.IsFutureNullGeodesicallyIncomplete`. These are definitions, not a proof of the implication.
- R. Penrose, [*Gravitational collapse and space-time singularities*](https://doi.org/10.1103/PhysRevLett.14.57), Physical Review Letters 14 (1965), pp. 57–59 (not read; unverified).
- Null convergence formulation: J. M. M. Senovilla and D. Garfinkle, [*The 1965 Penrose singularity theorem*](https://doi.org/10.1088/0264-9381/32/12/124008), Classical and Quantum Gravity 32 (2015), 124008, arXiv:1410.5226v2, §3, equation (6) on null vectors, and §4, Theorem 2 (not read; unverified).
- Focusing and the quantitative form with the Einstein equations and the null energy condition: E. Witten, [*Light rays, singularities, and all that*](https://doi.org/10.1103/RevModPhys.92.045004), Reviews of Modern Physics 92 (2020), 045004, arXiv:1901.03928v6, §§5.4–5.6, especially equation (5.11) and the bound in §5.6 (not read; unverified).
