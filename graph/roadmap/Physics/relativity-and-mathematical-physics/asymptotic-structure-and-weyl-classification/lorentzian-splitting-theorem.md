# Lorentzian splitting theorem

A spacetime with non-negative timelike Ricci curvature that contains a complete timelike line, and is either globally hyperbolic or timelike geodesically complete, splits isometrically as a static product of a time line with a complete Riemannian manifold. This is the Lorentzian analogue of the Cheeger–Gromoll splitting theorem and a rigidity counterpart of the Hawking–Penrose singularity theorems: a timelike geodesically complete spacetime that satisfies the strong energy condition and contains a timelike line must be static.

Setting: Let $(M, g)$ be a connected, time-oriented Lorentzian manifold of dimension $n \ge 2$ with Lorentzian distance (time separation) $d: M \times M \to [0, \infty]$. Assume the timelike convergence condition $\mathrm{Ric}(v, v) \ge 0$ for every timelike vector $v$. A timelike line is an inextendible future-directed timelike geodesic $\gamma: \mathbb{R} \to M$ such that $d(\gamma(s), \gamma(t)) = L(\gamma|_{[s,t]})$ for all $s < t$, where $L$ denotes Lorentzian length; it is complete when its affine parameter ranges over all of $\mathbb{R}$.

**Theorem (Eschenburg 1988; Galloway 1989; Newman 1990).** Suppose $(M, g)$ satisfies the timelike convergence condition, contains a complete timelike line $\gamma$, and is either globally hyperbolic or timelike geodesically complete. Then $(M, g)$ is isometric to a product

$$\left(\mathbb{R} \times S,\; -dt^2 + h\right),$$

where $(S, h)$ is a complete Riemannian manifold, and the isometry can be chosen so that $\gamma$, parametrised by proper time, corresponds to a curve $t \mapsto (t, x_0)$. Eschenburg proved this under both global hyperbolicity and timelike geodesic completeness, Galloway removed the completeness assumption in the globally hyperbolic case, and Newman proved the timelike geodesically complete case, confirming a conjecture of Yau.

## Depends on

- [Spacetime](../lorentzian-geometry-and-causal-structure/spacetime.md)
- [Lorentzian metric](../lorentzian-geometry-and-causal-structure/lorentzian-metric.md)
- [Ricci tensor](../lorentzian-geometry-and-causal-structure/ricci.md)
- [Lorentzian causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)
- [Cauchy hypersurface](../lorentzian-geometry-and-causal-structure/is-cauchy-hypersurface.md)

## Proof depends on

- [Timelike Raychaudhuri equation and conjugate points](../causal-hierarchy-and-einstein-cauchy-problem/timelike-raychaudhuri-equation-and-conjugate-points.md)
- [Geroch–Bernal–Sánchez splitting theorem](../causal-hierarchy-and-einstein-cauchy-problem/geroch-bernal-sanchez-splitting-theorem.md)
- [Lorentzian causal hierarchy](../causal-hierarchy-and-einstein-cauchy-problem/lorentzian-causal-hierarchy.md)

## Expansion

1. Define the Lorentzian distance, its lower semicontinuity, and its finiteness and continuity on globally hyperbolic spacetimes; define timelike rays and lines.
2. Define the Busemann functions $b^{\pm}$ associated with the future and past halves of $\gamma$, and prove $b^+ + b^- \ge 0$ with equality on $\gamma$.
3. Construct asymptotic rays (co-rays) from points near $\gamma$ and prove that $b^{\pm}$ are continuous near $\gamma$ and admit smooth support functions at each point.
4. Use the timelike Raychaudhuri equation and the timelike convergence condition to show that $b^{\pm}$ satisfy a mean-curvature or d'Alembertian inequality in the support sense near $\gamma$.
5. Apply a maximum principle (on spacelike hypersurfaces through $\gamma$, following Eschenburg, or the arguments of Galloway and Newman) to conclude $b^+ + b^- = 0$ near $\gamma$, so that $b = b^+$ is smooth with $\nabla b$ a unit timelike vector field.
6. Prove that $\nabla b$ is parallel, using a Bochner-type identity and $\mathrm{Ric} \ge 0$ on timelike vectors, which gives a local isometric splitting.
7. Globalize the splitting using global hyperbolicity (through a Cauchy-surface argument) or timelike geodesic completeness, and show that the level sets of $b$ are complete Riemannian manifolds.

## Sources

- J.-H. Eschenburg, *The splitting theorem for space-times with strong energy condition*, Journal of Differential Geometry **27** (3), 477–491 (1988). The splitting theorem for globally hyperbolic, timelike geodesically complete spacetimes.
- G. J. Galloway, *The Lorentzian splitting theorem without the completeness assumption*, Journal of Differential Geometry **29** (2), 373–387 (1989). The globally hyperbolic case without completeness.
- R. P. A. C. Newman, *A proof of the splitting conjecture of S.-T. Yau*, Journal of Differential Geometry **31**, 163–184 (1990). The timelike geodesically complete case.
- J. K. Beem, P. E. Ehrlich, K. L. Easley, *Global Lorentzian Geometry*, 2nd edition, Marcel Dekker (1996). ISBN 0-8247-9324-2. Chapter 14, The Splitting Problem in Global Lorentzian Geometry; Section 14.4, The Proof of the Lorentzian Splitting Theorem.
