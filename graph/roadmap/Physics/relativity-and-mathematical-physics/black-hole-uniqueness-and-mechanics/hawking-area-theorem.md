# Hawking's area theorem

In a spacetime satisfying the null energy condition, the area of cross-sections of a future event horizon with future-complete generators cannot decrease toward the future (the second law of black hole mechanics); Chruściel, Delay, Galloway and Howard proved this without any smoothness assumption on the horizon.

Setting: signature $(-,+,+,+)$, units $G=c=1$. Let $(M,g)$ be a smooth four-dimensional time-oriented spacetime satisfying the null energy condition $\mathrm{Ric}(k,k)\ge 0$ for every null vector $k$. A future horizon is a closed achronal topological hypersurface $\mathcal{H}$ ruled by null geodesic generators: through each point of $\mathcal{H}$ passes a future-inextendible null geodesic contained in $\mathcal{H}$, so generators may have past endpoints on $\mathcal{H}$ but never future endpoints. Such a hypersurface is Lipschitz. The model case is the event horizon, the boundary of the past of a regular future null infinity. The boundary $\partial J^-(\Omega)$ of the past of an arbitrary set $\Omega$ need not be a future horizon: for one event of Minkowski space it is the past cone, whose generators end at the vertex. For a spacelike hypersurface $\Sigma$, $\mathrm{Area}(\mathcal{H}\cap\Sigma)$ denotes the two-dimensional Hausdorff measure with respect to the induced Riemannian metric on $\Sigma$.

**Theorem (Hawking 1971; Chruściel–Delay–Galloway–Howard 2001).** Let $\mathcal{H}$ be a future horizon in $(M,g)$ whose null generators are future complete, and let $\Sigma_1,\Sigma_2$ be spacelike Cauchy surfaces of a globally hyperbolic open set containing $\mathcal{H}$, with $\Sigma_1\subset J^-(\Sigma_2)$ and $\mathcal{H}\cap\Sigma_1$, $\mathcal{H}\cap\Sigma_2$ compact. Then

$$
\mathrm{Area}(\mathcal{H}\cap\Sigma_1)\le\mathrm{Area}(\mathcal{H}\cap\Sigma_2).
$$

Hawking's original argument assumed strong future asymptotic predictability in place of future completeness of the generators, and a piecewise smooth horizon; the theorem of Chruściel–Delay–Galloway–Howard requires no regularity of $\mathcal{H}$ beyond the definition of a future horizon above.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Null convergence condition](../lorentzian-geometry-and-causal-structure/null-convergence.md)
- [Cauchy hypersurface](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)
- [Chronological and causal futures](../causal-hierarchy-and-einstein-cauchy-problem/chronological-and-causal-futures.md)

## Proof depends on

- [Focusing of null geodesic congruences](../black-holes-and-singularities/null-congruence-focusing.md)

## Expansion

(1) Define future horizons and their null generators and prove that they are Lipschitz hypersurfaces; (2) at points where $\mathcal{H}$ is smooth, define the expansion $\theta$ of the generator congruence and derive the Raychaudhuri equation $\frac{d\theta}{d\lambda}=-\frac12\theta^2-|\sigma|^2-\mathrm{Ric}(k,k)$; (3) show $\theta\ge 0$: if $\theta<0$ somewhere, the null energy condition forces a conjugate point at finite affine parameter, after which the generator leaves $\mathcal{H}$, contradicting future completeness; (4) prove semiconvexity of horizons and Alexandrov-type second differentiability almost everywhere, giving a weak expansion inequality; (5) compare areas by flowing $\mathcal{H}\cap\Sigma_1$ along generators to $\Sigma_2$ and using the area formula for Lipschitz maps and the coarea formula; (6) handle the set of generator endpoints, which has measure zero in $\mathcal{H}$ but can have positive area in an individual section.

## Sources

- S. W. Hawking, Gravitational radiation from colliding black holes, Physical Review Letters 26 (1971), 1344–1346, doi:10.1103/PhysRevLett.26.1344.
- S. W. Hawking and G. F. R. Ellis, The Large Scale Structure of Space-Time, Cambridge University Press, 1973, Section 9.2, ISBN 978-0-521-09906-6.
- P. T. Chruściel, E. Delay, G. J. Galloway and R. Howard, Regularity of horizons and the area theorem, Annales Henri Poincaré 2 (2001), 109–178, doi:10.1007/PL00001029.
