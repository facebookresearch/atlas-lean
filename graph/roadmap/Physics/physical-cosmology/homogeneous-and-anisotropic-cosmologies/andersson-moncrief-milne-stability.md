# Andersson–Moncrief future nonlinear stability of the Milne universe

Lorentz cone spacetimes over closed negative Einstein manifolds, the compact quotients of the Milne universe in dimension $3+1$, are future nonlinearly stable among vacuum solutions: small perturbations are future complete and their rescaled geometry converges to a negative Einstein metric.

Setting: vacuum Einstein equations $\mathrm{Ric}(g) = 0$ on $\mathbb{R} \times \Sigma$, where $\Sigma$ is a closed orientable $n$-manifold, $n \ge 3$, carrying a negative Einstein metric $\gamma$ with $\mathrm{Ric}(\gamma) = -\tfrac{n-1}{n^2}\gamma$, assumed stable in the sense of the source (for $n = 3$, $\gamma$ is hyperbolic). The background is the Lorentz cone $g_\gamma = -dt^2 + \tfrac{t^2}{n^2}\gamma$ on $(0,\infty) \times \Sigma$, which is Ricci flat and is flat when $\gamma$ is hyperbolic. Its slices $\{t = \text{const}\}$ have constant mean curvature $\tau = -n/t$.

**Theorem (Andersson–Moncrief 2004, 2011).** Let $(g_0,k_0)$ be vacuum constraint data on $\Sigma$ with constant mean curvature $\tau_0 < 0$ that are sufficiently close, in a Sobolev norm of sufficiently high order (as specified in the source), to the data $\big(\tau_0^{-2}\gamma,\ \tfrac{1}{n\tau_0}\gamma\big)$ induced by $g_\gamma$. Then the maximal globally hyperbolic development is future causally geodesically complete and globally foliated by constant-mean-curvature hypersurfaces with $\tau \in [\tau_0, 0)$; as $\tau \uparrow 0$ the rescaled metrics $\tau^2 g(\tau)$ converge to a negative Einstein metric in the deformation space of $\gamma$, and the rescaled trace-free second fundamental form tends to zero. The 2004 paper treats $n = 3$; the 2011 paper treats $n \ge 3$.

## Depends on

- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)

## Proof depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)

## Expansion

1. Verify that $g_\gamma$ is Ricci flat exactly when $\mathrm{Ric}(\gamma) = -\tfrac{n-1}{n^2}\gamma$ and compute its mean curvature $\tau = -n/t$.
2. Set up the Einstein evolution in constant-mean-curvature spatially harmonic gauge, with elliptic equations for lapse and shift.
3. Rescale by $\tau$ and use the logarithmic time $T = -\ln(\tau/\tau_0)$ to obtain an autonomous system with $\gamma$ as a fixed point.
4. Analyse the Einstein operator on trace-free divergence-free tensors and use the stability assumption to obtain a spectral gap.
5. Construct corrected energies that decay exponentially in $T$ and close the global existence argument; deal with the deformation space of Einstein metrics by modulation.
6. Deduce future causal geodesic completeness and convergence of $\tau^2 g(\tau)$.

## Sources

- L. Andersson and V. Moncrief, "Future complete vacuum spacetimes", in P. T. Chruściel and H. Friedrich (eds.), The Einstein Equations and the Large Scale Behavior of Gravitational Fields, Birkhäuser, Basel, 2004. DOI: 10.1007/978-3-0348-7953-8_8. Main theorem for $n = 3$.
- L. Andersson and V. Moncrief, "Einstein spaces as attractors for the Einstein flow", Journal of Differential Geometry 89 (2011), no. 1, 1–47. DOI: 10.4310/jdg/1324476750. Main theorem for $n \ge 3$.
