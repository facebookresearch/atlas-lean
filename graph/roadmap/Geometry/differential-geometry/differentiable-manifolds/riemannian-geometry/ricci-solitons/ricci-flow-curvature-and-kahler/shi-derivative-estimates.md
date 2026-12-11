# Shi's derivative estimates and curvature blow-up along Ricci flow

Uniform bounds on the Riemann curvature tensor along Ricci flow automatically control every covariant derivative $\nabla^m \operatorname{Rm}$ for positive times with scale-invariant $t^{-m/2}$ decay, implying that any finite-time singularity on a closed manifold forces $\sup_M |\operatorname{Rm}|$ to blow up at least at rate $(T - t)^{-1}$.

Let $(M^n, g(t))$ ($n \ge 2$) be a smooth solution of Hamilton's Ricci flow $\partial_t g = -2\operatorname{Ric}(g)$.

1. (**Shi's global derivative estimates.**) Suppose $M$ is compact without boundary (or complete with bounded curvature on $[0, T]$), $K > 0$, $\alpha > 0$, and $0 < T \le \alpha / K$. If $|\operatorname{Rm}(x, t)|_{g(t)} \le K$ for all $(x, t) \in M \times [0, T]$, then for every integer $m \ge 1$ there exists a constant $C = C(n, m, \alpha) > 0$ such that

$$|\nabla^m \operatorname{Rm}(x, t)|_{g(t)} \le \frac{C K}{t^{m/2}} \qquad \text{for all } (x, t) \in M \times (0, T].$$

2. (**Shi's local derivative estimates.**) For any point $x_0 \in M$, radius $r > 0$, and $K > 0$ such that the closed ball $\overline{B_{g(0)}(x_0, r)}$ is compact in $M$ and $|\operatorname{Rm}(x, t)|_{g(t)} \le K$ on $B_{g(0)}(x_0, r) \times [0, T]$ with $0 < T \le \alpha / K$, for every integer $m \ge 1$ there exists $C = C(n, m, \alpha) > 0$ such that

$$|\nabla^m \operatorname{Rm}(x_0, t)|_{g(t)} \le C K \left(\frac{1}{r^2} + \frac{1}{t} + K\right)^{m/2} \qquad \text{for all } t \in (0, T].$$

3. (**Hamilton's finite-time blow-up criterion.**) If $M$ is compact without boundary and $g(t)$ is a maximal smooth Ricci flow on $[0, T)$ with finite maximal existence time $T < \infty$, then there exists a dimensional constant $c(n) > 0$ such that

$$\sup_{x \in M} |\operatorname{Rm}(x, t)|_{g(t)} \ge \frac{c(n)}{T - t} \qquad \text{for all } t \in [0, T),$$

and in particular $\limsup_{t \to T^-} \sup_{x \in M} |\operatorname{Rm}(x, t)|_{g(t)} = +\infty$.

## Depends on

- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](../ricci-flow-and-perelman-monotonicity/hamilton-deturck-short-time-existence.md)
- [Uhlenbeck's moving-frame trick and curvature-operator evolution along Ricci flow](uhlenbeck-trick-and-curvature-evolution.md)

## Proof depends on

- [Hamilton–DeTurck short-time existence and uniqueness of Ricci flow](../ricci-flow-and-perelman-monotonicity/hamilton-deturck-short-time-existence.md)
- [Uhlenbeck's moving-frame trick and curvature-operator evolution along Ricci flow](uhlenbeck-trick-and-curvature-evolution.md)
- [Hamilton's tensor and invariant-cone maximum principles](hamilton-tensor-maximum-principle.md)

## Sources

- W.-X. Shi, [*Deforming the metric on complete Riemannian manifolds*](https://doi.org/10.4310/jdg/1214443292), J. Differential Geom. 30 (1989), 223–301, Theorem 1.1 and §7.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS Mathematical Surveys and Monographs 110, 2004, Ch. 6, §6.7, Theorem 6.48, and Ch. 7, §§7.1–7.2, Theorems 7.1 and 7.11.
