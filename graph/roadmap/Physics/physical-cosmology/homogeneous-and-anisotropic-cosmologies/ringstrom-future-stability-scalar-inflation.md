# Ringström's future nonlinear stability of Einstein–scalar-field inflation

Accelerated expansion driven by a nonlinear scalar field sitting near a positive non-degenerate minimum of its potential is future globally nonlinearly stable: small perturbations of the corresponding exponentially expanding solutions remain future geodesically complete and isotropize.

Setting: four dimensions, units $c = 8\pi G = 1$, Einstein–nonlinear scalar field system

$$
G_{ab} = \nabla_a\phi\nabla_b\phi - \Big(\tfrac12 g^{cd}\nabla_c\phi\nabla_d\phi + V(\phi)\Big)g_{ab}, \qquad \Box_g\phi = V'(\phi),
$$

with $V \in C^\infty(\mathbb{R})$, $V(0) = V_0 > 0$, $V'(0) = 0$ and $V''(0) > 0$. Put $H = \sqrt{V_0/3}$. The reference solution on $\mathbb{R} \times T^3$ is $g_{\mathrm{ref}} = -dt^2 + e^{2Ht}\sum_i (dx^i)^2$, $\phi_{\mathrm{ref}} = 0$. Initial data $(h, k, \phi_0, \phi_1)$ on $T^3$ satisfy the Einstein constraint equations with this matter.

**Theorem (Ringström 2008).** If initial data on $T^3$ satisfying the constraints are close, in a Sobolev norm of sufficiently high order (as specified in the source), to the data induced by $(g_{\mathrm{ref}},\phi_{\mathrm{ref}})$ on $\{t = t_0\}$, then the maximal globally hyperbolic development is future causally geodesically complete; in suitable coordinates $(t,x) \in [t_0,\infty) \times T^3$ the rescaled spatial metric $e^{-2Ht}g_{ij}(t,\cdot)$ converges to a smooth Riemannian metric on $T^3$, the lapse tends to $1$, the shift tends to $0$, and $\phi$ and its derivatives decay exponentially. The source also exploits the spatial localization of the argument to treat other closed spatial topologies.

## Depends on

- [Einstein's equation with matter](../general-relativity-foundations/einstein-equation-with-matter.md)
- [Slow-roll scalar field cosmology](../expanding-universe/slow-roll-scalar-field-cosmology.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)

## Proof depends on

- [Einstein constraint equations](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)
- [Contracted Bianchi identity and conservation](../general-relativity-foundations/contracted-bianchi-conservation.md)

## Expansion

1. Verify that $(g_{\mathrm{ref}},\phi_{\mathrm{ref}})$ solves the system with $V_0 = 3H^2$ playing the role of a cosmological constant.
2. Formulate the system in generalized wave coordinates with gauge source functions adapted to exponential expansion, giving a quasilinear system of wave equations.
3. Prove local well-posedness and the continuation criterion for the reduced system, and propagation of the gauge condition when the constraints hold initially.
4. Derive energy estimates in which the expansion produces exponential damping of the rescaled perturbation and of the massive scalar field (using $V''(0) > 0$).
5. Close a bootstrap argument giving global existence on $[t_0,\infty)$ with exponential decay.
6. Deduce future causal geodesic completeness from the metric bounds and derive the asymptotic convergence of $e^{-2Ht}g_{ij}$.

## Sources

- H. Ringström, "Future stability of the Einstein-non-linear scalar field system", Inventiones Mathematicae 173 (2008), no. 1, 123–208. Main theorem.
- H. Friedrich, "On the existence of n-geodesically complete or future complete solutions of Einstein's field equations with smooth asymptotic structure", Communications in Mathematical Physics 107 (1986), 587–609. DOI: 10.1007/BF01205488. The vacuum $\Lambda > 0$ precursor.
