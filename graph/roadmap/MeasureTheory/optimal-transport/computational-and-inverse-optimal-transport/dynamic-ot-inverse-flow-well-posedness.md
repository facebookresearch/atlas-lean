# Well-posedness and sparse trajectory representation for dynamic inverse transport

The dynamic Benamou–Brenier regularized inverse flow problem admits global minimizers that depend weak-$*$ stably on noisy observations, converge as noise vanishes to minimum-regularization flow reconstructions, and for finite-dimensional sensor data admit sparse minimizers supported on finitely many $H^1$ particle trajectories.

**Theorem (Bredies–Fanzon, 2020; Bredies–Carioni–Fanzon–Romero, 2021).** Under the setting of [dynamic optimal-transport regularization](dynamic-inverse-transport-velocity-recovery.md) with compact convex $\Omega \subset \mathbb{R}^d$, weak-$*$-to-weak continuous linear $K : \mathcal{M}(Q) \to H$, and $\alpha, \beta > 0$, define the joint regularizer $J_\lambda(\rho, m) := \frac{1}{2}\mathcal{B}(\rho, m) + \lambda \rho(Q)$ ($\lambda := \beta / \alpha > 0$) on weak solutions of $\partial_t \rho + \nabla \cdot m = 0$.

1. **Existence, stability, and vanishing-noise convergence:** For every $y^\delta \in H$ and $\alpha, \beta > 0$, the variational problem $\min_{\partial_t \rho + \nabla \cdot m = 0} \bigl\{\frac{1}{2}\|K \rho - y^\delta\|_H^2 + \alpha J_\lambda(\rho, m)\bigr\}$ attains a global minimum $(\rho^*, m^*)$, which is weak-$*$ stable with respect to perturbations of $y^\delta$ in $H$. Fixing $\lambda > 0$ (so $\beta(\delta) = \lambda \alpha(\delta)$), if $\|y^\delta - K \rho^\dagger\|_H \le \delta$ for an exact finite-energy solution $(\rho^\dagger, m^\dagger)$ and $\alpha(\delta) \to 0^+$ with $\delta^2 / \alpha(\delta) \to 0$, then minimizers cluster weak-$*$ at a $J_\lambda$-minimizing solution of $K \rho = K \rho^\dagger$, $\partial_t \rho + \nabla \cdot m = 0$.
2. **Extremal-point sparse trajectory representation:** If $H = \mathbb{R}^M$ is finite-dimensional ($M$ sensor measurements), then there exists an optimal solution $(\rho^*, m^*)$ that is a finite nonnegative linear (conic) combination of at most $M$ atomic particle curves $\gamma_j \in H^1([0, 1]; \Omega)$:

$$
\rho^*_t = \sum_{j=1}^r c_j \delta_{\gamma_j(t)}, \qquad m^*_t = \sum_{j=1}^r c_j \dot{\gamma}_j(t)\, \delta_{\gamma_j(t)} \qquad (r \le M,\ c_j > 0),
$$

providing a sparse Lagrangian representation of recovered crowd, traffic, or fluid flows.

## Expansion

Split this frontier theorem into three modular sub-results: (1) weak-$*$ compactness of sublevel sets of $\frac{1}{2}\mathcal{B}(\rho, m) + \lambda \rho(Q)$ inside the weak-$*$ closed continuity-equation cone (combining total-mass control from $\beta > 0$, Cauchy–Schwarz momentum bound $|m|(Q) \le \sqrt{\rho(Q)\mathcal{B}(\rho, m)}$, and Banach–Alaoglu), proving (1) via Banach-space variational well-posedness; (2) characterization of the extreme points of the unit ball $\{(\rho, m) : \partial_t \rho + \nabla \cdot m = 0,\ \frac{1}{2}\mathcal{B}(\rho, m) + \lambda \rho(Q) \le 1\}$ as single weighted $H^1$ curves $(c \delta_{\gamma(t)}, c \dot\gamma(t) \delta_{\gamma(t)})$ via Ambrosio's superposition principle; and (3) application of the Boyer–Chambolle–De Castro–Duval–de Gournay–Weiss representer theorem for $M$-dimensional observations to establish (2).

## Depends on

- [Dynamic optimal-transport regularization for velocity-field and flow recovery](dynamic-inverse-transport-velocity-recovery.md)
- [Weak solutions of the continuity equation in probability spaces](../geometric-and-dynamic-optimal-transport/continuity-equation-weak-solutions.md)
- [Benamou–Brenier kinetic action functional](../geometric-and-dynamic-optimal-transport/benamou-brenier-action-functional.md)

## Proof depends on

- [Dynamic optimal-transport regularization for velocity-field and flow recovery](dynamic-inverse-transport-velocity-recovery.md)
- [Weak solutions of the continuity equation in probability spaces](../geometric-and-dynamic-optimal-transport/continuity-equation-weak-solutions.md)
- [Benamou–Brenier kinetic action functional](../geometric-and-dynamic-optimal-transport/benamou-brenier-action-functional.md)
- [Ambrosio's superposition principle for the continuity equation](../geometric-and-dynamic-optimal-transport/superposition-principle-continuity-equation.md)

## Sources

- K. Bredies and S. Fanzon, [*An optimal transport approach for solving dynamic inverse problems in spaces of Radon measures*](https://doi.org/10.1051/m2an/2020056), ESAIM Math. Model. Numer. Anal. 54(6) (2020), 2351–2382: Section 4, Theorems 4.1–4.4.
- K. Bredies, M. Carioni, S. Fanzon, and F. Romero, [*On the extremal points of the ball of the Benamou–Brenier energy*](https://doi.org/10.1112/blms.12509), Bull. Lond. Math. Soc. 53(5) (2021), 1436–1452: Theorem 8 and Corollary 10.
