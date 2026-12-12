# Rodnianski–Speck nonlinear stability of quiescent Big Bang singularities

Kasner-type Big Bang singularities of the Einstein–scalar field system are dynamically stable in the sub-critical regime: perturbations of the data on a constant-time slice still collapse toward a spacelike, curvature-singular, quiescent Big Bang.

Setting: spatial dimension $D \ge 3$, units with $8\pi G = 1$, Einstein–scalar field system $\mathrm{Ric}(g) = d\phi \otimes d\phi$, $\Box_g\phi = 0$ on $(0,1] \times T^D$. The generalized Kasner solutions are

$$
g_K = -dt^2 + \sum_{i=1}^D t^{2q_i}(dx^i)^2, \qquad \phi_K = B\ln t, \qquad \sum_i q_i = 1, \qquad \sum_i q_i^2 + B^2 = 1.
$$

A Kasner solution is sub-critical if $\max_{I,J,K \in \{1,\dots,D\},\, I < J}(q_I + q_J - q_K) < 1$. The FLRW stiff solution ($D = 3$, $q_i = 1/3$, $B^2 = 2/3$) is sub-critical; vacuum ($B = 0$) sub-critical Kasner solutions exist when $D \ge 10$.

**Theorem (Rodnianski–Speck 2018; Fournodavlos–Rodnianski–Speck 2023).** Let $(g_K,\phi_K)$ be sub-critical. Initial data on $\{t = 1\} \cong T^D$ satisfying the constraints and sufficiently close to the Kasner data in a Sobolev norm of sufficiently high order (as specified in the source) have a past maximal globally hyperbolic development diffeomorphic to $(0,1] \times T^D$, foliated by constant-mean-curvature hypersurfaces $\{t = \text{const}\}$ with mean curvature $-1/t$. As $t \downarrow 0$: the solution is asymptotically Kasner-like, with the eigenvalues of $-t\,k^i{}_j$ and $t\,\partial_t\phi$ converging to functions $q_i^\infty(x)$ and $B^\infty(x)$ satisfying the Kasner relations; the Kretschmann scalar $R_{\alpha\beta\gamma\delta}R^{\alpha\beta\gamma\delta}$ blows up like $t^{-4}$; and every past-directed causal geodesic reaches $\{t = 0\}$ in finite affine parameter. Rodnianski and Speck (2018) proved linear stability for Kasner backgrounds close to FLRW and outlined the nonlinear stability of FLRW; Fournodavlos, Rodnianski and Speck (2023) proved the nonlinear statement in the whole sub-critical regime.

## Depends on

- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)
- [Hawking's cosmological singularity theorem](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/hawking-cosmological-singularity-theorem.md)

## Proof depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Contracted Bianchi identity and conservation](../general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

1. Verify the Kasner relations and characterize the sub-critical set; check the FLRW stiff case and the vacuum case $D \ge 10$.
2. Formulate the system in constant-mean-curvature time with transported spatial coordinates, with elliptic lapse equation.
3. Prove the approximate monotonicity identity for the linearized system about Kasner.
4. Derive nonlinear energy estimates with $t$-weights in which the sub-critical condition controls the borderline terms from spatial curvature.
5. Close a bootstrap on $(0,1]$ and prove convergence of the rescaled second fundamental form and scalar-field time derivative.
6. Compute the Kretschmann scalar asymptotics and deduce past causal geodesic incompleteness.

## Sources

- I. Rodnianski and J. Speck, "A regime of linear stability for the Einstein-scalar field system with applications to nonlinear Big Bang formation", Annals of Mathematics 187 (2018), no. 1, 65–156. DOI: 10.4007/annals.2018.187.1.2. Linear stability and outline of nonlinear FLRW stability.
- G. Fournodavlos, I. Rodnianski and J. Speck, "Stable Big Bang formation for Einstein's equations: the complete sub-critical regime", Journal of the American Mathematical Society 36 (2023), no. 3, 827–916. arXiv: 2012.05888. Main theorem.
