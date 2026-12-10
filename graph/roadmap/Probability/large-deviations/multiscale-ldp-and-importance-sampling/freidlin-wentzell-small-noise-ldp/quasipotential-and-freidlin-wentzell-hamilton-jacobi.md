# Freidlin–Wentzell quasipotential and Hamilton–Jacobi equation

The Freidlin–Wentzell quasipotential $V(x_0, y)$ is the minimal action cost to move from an equilibrium $x_0$ to a state $y$ over arbitrary finite horizons, and satisfies a stationary Hamilton–Jacobi equation.

Let $b : \mathbb{R}^d \to \mathbb{R}^d$ and $\sigma : \mathbb{R}^d \to \mathbb{R}^{d \times m}$ be bounded and globally Lipschitz with $a(x) := \sigma(x)\sigma(x)^\top$ uniformly positive definite, and let $I_{x, T}$ be the Freidlin–Wentzell action functional. For $x, y \in \mathbb{R}^d$, the **quasipotential** from $x$ to $y$ is

$$
V(x, y) := \inf \bigl\{ I_{x, T}(\varphi) : T > 0,\; \varphi \in C([0, T], \mathbb{R}^d),\; \varphi(0) = x,\; \varphi(T) = y \bigr\} \in [0, \infty).
$$

For an asymptotically stable equilibrium $x_0$ of $\dot{\varphi} = b(\varphi)$ with basin of attraction $D$, the function $V(y) := V(x_0, y)$ is continuous and nonnegative on $D$ with $V(x_0) = 0$, and at every point of differentiability (and globally in the viscosity sense) satisfies the **Freidlin–Wentzell Hamilton–Jacobi equation**

$$
b(y) \cdot \nabla V(y) + \frac{1}{2} \nabla V(y)^\top a(y) \nabla V(y) = 0.
$$

In the reversible gradient case $b = -\nabla U$ and $a = I_d$ ($dX^\varepsilon_t = -\nabla U(X^\varepsilon_t)\,dt + \sqrt{\varepsilon}\,dW_t$), $V(x_0, y) = 2\bigl(U(y) - U(x_0)\bigr)$ on the basin of attraction of a local minimum $x_0$, recovering the Kramers–Arrhenius barrier factor $2\Delta U$.

## Depends on

- [Cameron–Martin space and Freidlin–Wentzell action functional](cameron-martin-space-and-freidlin-wentzell-action-functional.md)
- [Freidlin–Wentzell large deviation principle for small-noise diffusions](freidlin-wentzell-ldp-for-small-noise-sdes.md)

## Proof depends on

- [Cameron–Martin space and Freidlin–Wentzell action functional](cameron-martin-space-and-freidlin-wentzell-action-functional.md)
- [Freidlin–Wentzell large deviation principle for small-noise diffusions](freidlin-wentzell-ldp-for-small-noise-sdes.md)

## Sources

- M. I. Freidlin and A. D. Wentzell, *Random Perturbations of Dynamical Systems*, 3rd ed., Springer (2012), Chapter 4, Sections 4.1–4.3, [Springer](https://doi.org/10.1007/978-3-642-25847-3).
- A. Dembo and O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (2010; 2nd ed., orig. 1998), Chapter 5, Section 5.7, [Springer](https://doi.org/10.1007/978-3-642-03311-7).
