# Chapman–Enskog zeroth-order expansion and compressible Euler equations

In the formal small-Knudsen-number expansion $f_\varepsilon = f_0 + \varepsilon f_1 + O(\varepsilon^2)$ of the Boltzmann equation, the leading order $Q(f_0, f_0) = 0$ forces $f_0$ to be a local Maxwellian whose moments satisfy the compressible Euler equations.

Consider a formal power-series family $f_\varepsilon = f_0 + \varepsilon f_1 + \varepsilon^2 f_2 + \cdots$ solving the scaled spatially inhomogeneous Boltzmann equation

$$
\partial_t f_\varepsilon + v \cdot \nabla_x f_\varepsilon = \frac{1}{\varepsilon}\, Q(f_\varepsilon, f_\varepsilon)
$$

as $\varepsilon \downarrow 0$, with $f_0 > 0$ smooth and rapidly decaying in $v$ and positive almost-everywhere cutoff kernel $B$.

**Theorem (Zeroth-order Chapman–Enskog / Hilbert closure).**

1. (Local thermodynamic equilibrium.) Equating coefficients of $\varepsilon^{-1}$ gives $Q(f_0, f_0) = 0$, so by the H-theorem and classification of collision invariants, $f_0(t, x, v) = \mathcal{M}_{\rho, u, T}(v)$ is a local Maxwellian parameterized by smooth fields $\rho(t, x) > 0$, $u(t, x) \in \mathbb{R}^3$, and $T(t, x) > 0$.

2. (Euler stress and heat flux.) Evaluating the macroscopic pressure tensor and heat flux on $f_0 = \mathcal{M}_{\rho, u, T}$ gives isotropic ideal-gas pressure and zero heat conduction:

$$
P_{ij}^{(0)} = \rho T\, \delta_{ij},
\qquad
q^{(0)} = 0.
$$

3. (Compressible Euler equations.) Substituting $f_0 = \mathcal{M}_{\rho, u, T}$ into the local conservation laws (equivalently, imposing the solvability condition $f_0^{-1}(\partial_t + v \cdot \nabla_x)f_0 \in (\ker L_{f_0})^\perp$ in $L^2(f_0\, dv)$ at order $\varepsilon^0$) yields the *compressible Euler system* for an ideal monatomic gas ($p = \rho T$, adiabatic index $\gamma_{\mathrm{ad}} = 5/3$):

$$
\partial_t \rho + \nabla_x \cdot (\rho u) = 0,
\qquad
\rho (\partial_t u + u \cdot \nabla_x u) + \nabla_x (\rho T) = 0,
$$

$$
\partial_t T + u \cdot \nabla_x T + \frac{2}{3}\, T\, (\nabla_x \cdot u) = 0.
$$

## Depends on

- [Local conservation laws and entropy inequality of the Boltzmann equation](boltzmann-local-conservation-laws.md): exact local conservation laws of mass, momentum, and energy
- [Linearized Boltzmann operator, kernel, and Grad coercivity](linearized-boltzmann-operator-and-spectral-gap.md): linearized Boltzmann operator and its 5-dimensional kernel
- [Classification of elastic binary collision invariants](classification-of-elastic-collision-invariants.md): collision invariants characterizing $Q(f_0, f_0) = 0$

## Proof depends on

- [Local conservation laws and entropy inequality of the Boltzmann equation](boltzmann-local-conservation-laws.md): moment evaluation of $P$ and $q$ on $\mathcal{M}_{\rho, u, T}$
- [Linearized Boltzmann operator, kernel, and Grad coercivity](linearized-boltzmann-operator-and-spectral-gap.md): Fredholm orthogonality to $\ker L_{f_0}$
- [Equality in the H-theorem forces a Maxwellian](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/maxwellians-and-equality-in-the-h-theorem.md): $Q(f_0, f_0) = 0$ forces a local Maxwellian

## Sources

- S. Chapman and T. G. Cowling, *The Mathematical Theory of Non-Uniform Gases*, 3rd ed., Cambridge University Press, 1970, Chapter 7, [ISBN 978-0-521-40844-8](https://www.cambridge.org/9780521408448).
- L. Saint-Raymond, *Hydrodynamic Limits of the Boltzmann Equation*, Lecture Notes in Mathematics 1971, Springer, 2009, Chapter 1, §1.3, [doi:10.1007/978-3-540-92847-8](https://doi.org/10.1007/978-3-540-92847-8).
