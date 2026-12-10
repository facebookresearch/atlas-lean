# McCann's displacement convexity theorem for internal energies

If an internal-energy density $A : [0, \infty) \to \mathbb{R}$ satisfies McCann's condition (A1) in dimension $d$, then the internal energy functional $\mathcal{U}(\rho\, dx) = \int_{\mathbb{R}^d} A(\rho(x))\, dx$ is convex along McCann displacement interpolation between compactly supported absolutely continuous probability measures.

**Theorem (McCann, 1997).** Let $d \ge 1$, and let $A : [0, \infty) \to \mathbb{R}$ be continuous, satisfy $A(0) = 0$, and satisfy [McCann's condition (A1)](../displacement-convexity/mc-cann-condition.md) in dimension $d$, meaning that $\lambda \mapsto \lambda^d A(\lambda^{-d})$ is convex and nonincreasing on $(0, \infty)$. Let $\mu_0 = \rho_0\, dx$ and $\mu_1 = \rho_1\, dx$ be compactly supported absolutely continuous probability measures on $\mathbb{R}^d$ (or more generally in $\mathcal{P}_2(\mathbb{R}^d)$ with $\int A(\rho_j(x))_+\, dx < \infty$ and $\int A(\rho_j(x))_-\, dx < \infty$), and let $\mu_t = \rho_t\, dx$ ($t \in [0, 1]$) be their unique [McCann displacement interpolation](mccann-displacement-interpolation.md). Then

$$
\int_{\mathbb{R}^d} A\bigl(\rho_t(x)\bigr)\, dx \le (1 - t) \int_{\mathbb{R}^d} A\bigl(\rho_0(x)\bigr)\, dx + t \int_{\mathbb{R}^d} A\bigl(\rho_1(x)\bigr)\, dx \qquad \text{for all } t \in [0, 1].
$$

**Proof.** Let $T = \nabla \psi$ be the Brenier map from $\mu_0$ to $\mu_1$, and set $T_t(x) := (1 - t) x + t \nabla \psi(x)$. By the Monge–Ampère change-of-variables formula for the convex map $T_t = \nabla(\frac{1-t}{2}|x|^2 + t\psi(x))$, its Aleksandrov Jacobian $J_t(x) := \det((1 - t) I + t D^2_A \psi(x))$ is positive $\mu_0$-a.e. and satisfies $\rho_t(T_t(x)) = \rho_0(x) / J_t(x)$ $\mu_0$-a.e. Changing variables $y = T_t(x)$ gives

$$
\int_{\mathbb{R}^d} A\bigl(\rho_t(y)\bigr)\, dy = \int_{\{\rho_0 > 0\}} J_t(x)\, A\!\left(\frac{\rho_0(x)}{J_t(x)}\right) dx.
$$

Since $D^2_A \psi(x) \succeq 0$ is symmetric positive semidefinite, Minkowski's determinant inequality implies that $t \mapsto J_t(x)^{1/d}$ is concave on $[0, 1]$. Composing this nonnegative concave function with the nonincreasing convex dilation profile $\lambda \mapsto \lambda^d A(\rho_0(x) \lambda^{-d})$ shows that $t \mapsto J_t(x) A(\rho_0(x)/J_t(x))$ is convex pointwise at $\mu_0$-a.e. $x$; integrating over $x$ completes the proof.

## Depends on

- [McCann's displacement interpolation](mccann-displacement-interpolation.md)
- [Monge–Ampère equation for the Brenier potential](monge-ampere-equation-for-brenier-potential.md)
- [McCann's condition (A1)](../displacement-convexity/mc-cann-condition.md)

## Proof depends on

- [McCann's displacement interpolation](mccann-displacement-interpolation.md)
- [Monge–Ampère equation for the Brenier potential](monge-ampere-equation-for-brenier-potential.md)
- [McCann's condition (A1)](../displacement-convexity/mc-cann-condition.md)

## Sources

- R. J. McCann, [*A convexity principle for interacting gases*](https://doi.org/10.1006/aima.1997.1634), Adv. Math. 128(1) (1997), 153–179: Lemma 2.1 and Theorem 2.2.
- C. Villani, [*Topics in Optimal Transportation*](https://doi.org/10.1090/gsm/058), AMS, 2003: Chapter 5, Theorem 5.15.
