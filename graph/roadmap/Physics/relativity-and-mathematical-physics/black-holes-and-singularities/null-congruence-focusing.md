# Focusing of null geodesic congruences

**Theorem.** In an $n$-dimensional spacetime satisfying the null convergence condition, along a geodesic of a twist-free null geodesic congruence whose expansion is $\theta_0 < 0$ at affine parameter $\lambda_0$, the expansion cannot stay finite beyond parameter $\lambda_0 + (n-2)/|\theta_0|$. For the null normals of a spacelike codimension-two surface, this divergence marks a focal point of the surface, reached at or before that parameter if the geodesic extends that far.

Setting. $(M, g)$ is a smooth time-oriented Lorentzian manifold of dimension $n \ge 3$ with $R_{ab} k^a k^b \ge 0$ for every null vector $k$ (the null convergence condition; under the Einstein equations, with or without a cosmological constant, it is equivalent to the null energy condition $T_{ab} k^a k^b \ge 0$). Let $k^a$ be the affinely parametrized tangent field of a smooth congruence of null geodesics with zero twist (for instance the null normals of a spacelike codimension-two surface), with expansion $\theta$ and shear $\sigma_{ab}$ defined on the $(n-2)$-dimensional screen space.

1. Along each geodesic, the null Raychaudhuri identity, decomposed into expansion and shear on the screen, reads

    $$
    \frac{d\theta}{d\lambda} = -\frac{\theta^2}{n-2} - \sigma_{ab}\sigma^{ab} - R_{ab} k^a k^b \le -\frac{\theta^2}{n-2}.
    $$

2. If $\theta$ is finite on $[\lambda_0, \lambda_1)$ along such a geodesic and $\theta(\lambda_0) = \theta_0 < 0$, then $\lambda_1 - \lambda_0 \le (n-2)/|\theta_0|$.

## Depends on

- [Time-oriented Lorentzian spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Null tangent vectors](../lorentzian-geometry-and-causal-structure/is-null.md)
- [Affinely parametrized geodesics](../lorentzian-geometry-and-causal-structure/is-geodesic-velocity-curve-on.md)
- [Ricci curvature](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md)
- [Screen and expansion of a null geodesic congruence](null-screen-expansion.md)
- [Null shear and twist](null-shear-and-twist.md)
- [Spacelike immersions](is-spacelike-immersion.md)
- [Normal vectors](is-normal-at.md)

## Proof depends on

- [Curvature of a covariant derivative](../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/extend-curvature.md)
- [Bracket criterion for zero torsion](../../../Geometry/differential-geometry/differentiable-manifolds/vector-bundles/covariant-derivatives-and-affine-connections/torsion-of-a-tangent-connection/torsion-free-bracket-criterion.md)
- [Screen expansion as a spacetime trace](null-screen-expansion.md)
- [Spacetime contractions of the symmetric and alternating parts of the null field derivative](null-shear-and-twist.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Expansion

- The null Raychaudhuri equation for an affinely parametrized twist-free congruence in dimension $n\ge 3$.
- The focal-point criterion for spacelike codimension-two surfaces in terms of divergence of the null expansion along their normal geodesics.
- The equivalence of null convergence and the null energy condition under the Einstein equations with arbitrary cosmological constant in dimension $n\ge 3$.

## Sources

- A. Raychaudhuri, "Relativistic cosmology. I", Physical Review 98 (1955), 1123–1126. https://doi.org/10.1103/PhysRev.98.1123
- S. W. Hawking and G. F. R. Ellis, *The Large Scale Structure of Space-Time*, Cambridge University Press, 1973, Chapter 4. https://doi.org/10.1017/CBO9780511524646
- R. M. Wald, *General Relativity*, University of Chicago Press, 1984, Chapter 9. https://doi.org/10.7208/chicago/9780226870373.001.0001
- E. Witten, "Light rays, singularities, and all that", Reviews of Modern Physics 92 (2020), 045004; arXiv:1901.03928v6, Section 5.4, eqs. (5.11)–(5.15) (the null Raychaudhuri equation in $D$ dimensions for the null normals of a codimension-two surface, and the focusing bound $(D-2)/w$). https://doi.org/10.1103/RevModPhys.92.045004
- J. M. M. Senovilla and D. Garfinkle, "The 1965 Penrose singularity theorem", Classical and Quantum Gravity 32 (2015), 124008; arXiv:1410.5226v2, Section 3, eqs. (4)–(6) (the Raychaudhuri equation for a hypersurface-orthogonal geodesic null field, and the name null convergence condition for (6) on null vectors). https://doi.org/10.1088/0264-9381/32/12/124008
