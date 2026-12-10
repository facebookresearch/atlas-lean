# Uhlenbeck's moving-frame trick and curvature-operator evolution along Ricci flow

Along Hamilton's Ricci flow, pulling back the evolving metric via Uhlenbeck's moving-frame bundle isometries proves that the Riemann curvature operator satisfies the reaction-diffusion equation $\partial_t \operatorname{Rm} = \Delta \operatorname{Rm} + \operatorname{Rm}^2 + \operatorname{Rm}^\#$ on a vector bundle with a time-independent fiber metric.

Let $(M^n, g(t))$, $t \in [0, T)$, be a smooth solution of Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$ on a smooth $n$-dimensional manifold $M$ without boundary ($n \ge 2$). Let $(V, h)$ be a smooth rank-$n$ real vector bundle over $M$ equipped with a time-independent bundle metric $h$ and an initial bundle isometry $u_0 : (V, h) \xrightarrow{\sim} (TM, g(0))$.

**Uhlenbeck's moving-frame trick.** The linear ordinary differential equation along each fiber

$$\frac{\partial u}{\partial t} = \operatorname{Ric}_{g(t)}^{\sharp} \circ u, \qquad u(0) = u_0,$$

admits a unique smooth solution $u(t) : V \to TM$ for $t \in [0, T)$ that remains a bundle isometry $u(t)^* g(t) = h$ for every $t \in [0, T)$. Pull back the Levi-Civita connection $\nabla^{g(t)}$ to a time-dependent $h$-compatible connection $D(t) = u(t)^* \nabla^{g(t)}$ on $V$, with analyst rough Laplacian $\Delta_{D(t)} = \operatorname{tr}_h(D(t)^2)$.

**Curvature-operator evolution.** Identifying $\Lambda^2 V^*$ with the Lie algebra $\mathfrak{so}(V, h)$ via $h$, the pulled-back Riemann curvature operator $\operatorname{Rm}(t) = u(t)^* \operatorname{Rm}_{g(t)} \in \Gamma(\operatorname{Sym}^2(\Lambda^2 V^*))$ satisfies the reaction-diffusion equation

$$\frac{\partial}{\partial t} \operatorname{Rm} = \Delta_{D(t)} \operatorname{Rm} + \operatorname{Rm}^2 + \operatorname{Rm}^{\#},$$

where $\operatorname{Rm}^2$ is the operator square on $\Lambda^2 V^*$ and $\operatorname{Rm}^{\#}$ is the Lie-algebra square defined in any $h$-orthonormal basis $\{\phi_\alpha\}$ of $\mathfrak{so}(V, h)$ with structure constants $[\phi_\alpha, \phi_\beta] = c_{\alpha\beta}^\gamma \phi_\gamma$ by

$$\left(\operatorname{Rm}^{\#}\right)_{\alpha\beta} = \sum_{\gamma, \delta, \xi, \eta} c_{\alpha}^{\gamma\xi} c_{\beta}^{\delta\eta} \operatorname{Rm}_{\gamma\delta} \operatorname{Rm}_{\xi\eta}.$$

Because $h$ is independent of $t$, the algebraic reaction field $Q(\operatorname{Rm}) = \operatorname{Rm}^2 + \operatorname{Rm}^{\#}$ depends only on the fixed Lie algebra $\mathfrak{so}(n)$, enabling invariant curvature-cone analysis via the fiberwise ODE $\frac{d}{dt} \operatorname{Rm} = \operatorname{Rm}^2 + \operatorname{Rm}^{\#}$.

## Depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Ricci curvature](../../curvature-of-riemannian-manifolds/ricci.md)
- [Laplace–Beltrami operator](../../spectral-geometry/laplace-beltrami-operator/laplacian.md)

## Proof depends on

- [Hamilton's Ricci flow equation](../ricci-flow-and-perelman-monotonicity/ricci-flow-equation.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../levi-civita-connection/levi-civita-exists-unique.md)
- [Riemann curvature endomorphism](../../curvature-of-riemannian-manifolds/riemann-curvature.md)
- [Scalar curvature and volume evolution along Ricci flow](../ricci-flow-and-perelman-monotonicity/ricci-flow-curvature-evolution.md)

## Sources

- R. S. Hamilton, [*Four-manifolds with positive curvature operator*](https://doi.org/10.4310/jdg/1214440433), J. Differential Geom. 24 (1986), 153–179, §3, Theorem 3.1.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS Mathematical Surveys and Monographs 110, 2004, Ch. 6, §6.2, Theorem 6.13, pp. 176–182.
