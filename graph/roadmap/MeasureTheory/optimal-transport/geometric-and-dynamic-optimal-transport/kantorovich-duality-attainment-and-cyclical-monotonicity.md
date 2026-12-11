# Kantorovich duality attainment and $c$-cyclical monotonicity optimality

Under mild integrability domination of a continuous cost $c$, the Kantorovich dual problem attains its maximum at a conjugate pair $(\varphi, \varphi^{\bar{c}})$ of $c$-concave potentials, and a finite-cost transport plan $\pi$ is optimal if and only if $\operatorname{supp}(\pi)$ is $c$-cyclically monotone.

**Theorem (Villani, Theorem 5.10).** Let $(X, \mu)$ and $(Y, \nu)$ be Polish probability spaces, let $c : X \times Y \to \mathbb{R}$ be continuous and bounded below by $c(x, y) \ge a(x) + b(y)$ for some $a \in L^1(\mu)$, $b \in L^1(\nu)$. Assume further that there exist $c_X \in L^1(\mu)$ and $c_Y \in L^1(\nu)$ with $c(x, y) \le c_X(x) + c_Y(y)$ for all $(x, y) \in X \times Y$, and the infimal transport cost is finite.

1. **Dual attainment:** There exists a $c$-concave potential $\varphi \in L^1(\mu)$ with $\varphi^{\bar{c}} \in L^1(\nu)$ attaining the Kantorovich dual supremum:

$$
\min_{\pi \in \Pi(\mu, \nu)} \int_{X \times Y} c\, d\pi = \int_X \varphi\, d\mu + \int_Y \varphi^{\bar{c}}\, d\nu = \max_{\psi\ c\text{-concave}} \left(\int_X \psi\, d\mu + \int_Y \psi^{\bar{c}}\, d\nu\right).
$$

2. **Optimality via $c$-cyclical monotonicity:** A transport plan $\pi \in \Pi(\mu, \nu)$ is optimal if and only if $\operatorname{supp}(\pi)$ is [$c$-cyclically monotone](c-cyclical-monotonicity.md) (equivalently, $\operatorname{supp}(\pi) \subseteq \partial^c \varphi$ for a $c$-concave dual maximizer $\varphi$).

**Proof sketch.** By Kantorovich duality for lower semicontinuous costs, the primal minimum equals the dual supremum. Taking a maximizing sequence of $c$-concave pairs $(\varphi_n, \varphi_n^{\bar{c}})$ normalized by $\inf \varphi_n = 0$ (or passing through a $c$-cyclically monotone support of an optimal plan $\pi^*$, which exists by Monge–Kantorovich existence), the Rockafellar–Rüschendorf theorem produces a $c$-concave potential $\varphi$ with $\operatorname{supp}(\pi^*) \subseteq \partial^c \varphi$. The upper domination $c \le c_X + c_Y$ ensures $\varphi \in L^1(\mu)$ and $\varphi^{\bar{c}} \in L^1(\nu)$, giving $\int \varphi\, d\mu + \int \varphi^{\bar{c}}\, d\nu = \int c\, d\pi^*$ and proving both (1) and the sufficiency of $c$-cyclical monotonicity; necessity follows from the standard support-swapping perturbation argument.

## Depends on

- [$c$-transform and $c$-concave potentials](c-transform-and-c-concave-functions.md)
- [$c$-cyclical monotonicity of transport plan supports](c-cyclical-monotonicity.md)
- [Rockafellar–Rüschendorf characterization of $c$-cyclical monotonicity](rockafellar-ruschendorf-c-cyclical-monotonicity.md)
- [Kantorovich duality for lower semicontinuous costs](../kantorovich-duality/kantorovich-duality-lsc.md)
- [Existence of an optimal transport plan](../monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)

## Proof depends on

- [$c$-transform and $c$-concave potentials](c-transform-and-c-concave-functions.md)
- [Rockafellar–Rüschendorf characterization of $c$-cyclical monotonicity](rockafellar-ruschendorf-c-cyclical-monotonicity.md)
- [Kantorovich duality for lower semicontinuous costs](../kantorovich-duality/kantorovich-duality-lsc.md)
- [Existence of an optimal transport plan](../monge-kantorovich-existence-theorem/monge-kantorovich-exists.md)

## Sources

- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer, 2009: Chapter 5, Theorem 5.10.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 1.6.3, Theorem 1.38.
