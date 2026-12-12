# Monge–Ampère equation for Brenier's convex potential

When $\mu = f\, \mathcal{L}^d$ and $\nu = g\, \mathcal{L}^d$ are absolutely continuous probability measures on $\mathbb{R}^d$, Brenier's convex optimal transport potential $\psi$ satisfies the Monge–Ampère equation $\det(D^2 \psi(x)) = f(x) / g(\nabla\psi(x))$ almost everywhere in the Aleksandrov/Brenier sense.

**Theorem (McCann, 1997).** Let $\mu = f\, \mathcal{L}^d$ and $\nu = g\, \mathcal{L}^d$ belong to $\mathcal{P}_2(\mathbb{R}^d)$ with densities $f, g \in L^1_+(\mathbb{R}^d)$, and let $\psi : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ be a convex potential whose gradient $T = \nabla\psi$ is the unique Brenier optimal transport map from $\mu$ to $\nu$.

1. **Brenier weak formulation:** For every bounded Borel function $h : \mathbb{R}^d \to \mathbb{R}$,

$$
\int_{\mathbb{R}^d} h\bigl(\nabla \psi(x)\bigr)\, f(x)\, dx = \int_{\mathbb{R}^d} h(y)\, g(y)\, dy.
$$

2. **Pointwise a.e. Monge–Ampère equation:** By Aleksandrov's theorem, the convex function $\psi$ is twice differentiable at $\mathcal{L}^d$-a.e. point of $\{f > 0\}$ with symmetric positive semidefinite Aleksandrov Hessian $D^2_A \psi(x)$, and for $\mu$-a.e. $x \in \mathbb{R}^d$, $g(\nabla\psi(x)) > 0$ and

$$
\det\bigl(D^2_A \psi(x)\bigr)\, g\bigl(\nabla \psi(x)\bigr) = f(x).
$$

When $\psi \in C^2(\Omega_0)$ on a domain $\Omega_0$ where $g(\nabla\psi) > 0$, and $f$ and $g$ are continuous, this holds at every point of $\Omega_0$ as $\det(D^2 \psi(x)) = f(x) / g(\nabla\psi(x))$.

## Depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)
- [Monge optimal transport problem and transport maps](monge-optimal-transport-problem.md)

## Proof depends on

- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Sources

- R. J. McCann, [*A convexity principle for interacting gases*](https://doi.org/10.1006/aima.1997.1634), Adv. Math. 128(1) (1997), 153–179: Section 4.
- C. Villani, [*Topics in Optimal Transportation*](https://doi.org/10.1090/gsm/058), AMS, 2003: Chapter 4, Theorem 4.8.
- A. Figalli, [*The Monge–Ampère Equation and Its Applications*](https://doi.org/10.4171/170), Zurich Lectures in Advanced Mathematics, EMS, 2017: Chapter 4.
