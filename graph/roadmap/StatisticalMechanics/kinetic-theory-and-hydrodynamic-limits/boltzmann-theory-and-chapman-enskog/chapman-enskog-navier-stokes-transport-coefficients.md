# First-order Chapman–Enskog Navier–Stokes closure and transport coefficients

Solving the first-order Chapman–Enskog linear integral equation $L_{\mathcal{M}} g_1 = -T^{-1/2} A \cdot \nabla_x T - B : \nabla_x u$ closes the conservation laws at order $\varepsilon$ into the compressible Navier–Stokes–Fourier equations with positive viscosity and conductivity.

In the Chapman–Enskog expansion $f_\varepsilon = \mathcal{M}(1 + \varepsilon g_1 + O(\varepsilon^2))$ around $\mathcal{M} = \mathcal{M}_{\rho, u, T}$ where the moments $(\rho, u, T)$ of $f_\varepsilon$ are matched exactly by $\mathcal{M}$ (so $g_1 \in (\ker L_{\mathcal{M}})^\perp$), let $V = (v - u) / \sqrt{T}$ be the rescaled peculiar velocity and define the Burnett vector and traceless symmetric tensor functions

$$
A(V) = \Big(\frac{|V|^2}{2} - \frac{5}{2}\Big) V,
\qquad
B_{ij}(V) = V_i V_j - \frac{1}{3} |V|^2 \delta_{ij}.
$$

Assume a homogeneous hard-potential angular-cutoff kernel $B(|v - v_*|, \cos\theta) = |v - v_*|^\gamma b(\cos\theta)$ with $\gamma \in [0, 1]$ ($\gamma = 0$ Maxwell molecules, $\gamma = 1$ hard spheres). Define the local linearized operator $L_{\mathcal{M}} g = -2\mathcal{M}^{-1} Q(\mathcal{M}, \mathcal{M} g)$ on $L^2(\mathbb{R}^3, \mathcal{M}\, dv)$; by scaling in $V = (v - u)/\sqrt{T}$, $L_{\mathcal{M}} = \rho\, T^{\gamma/2} L$, where $L$ is the normalized linearized Boltzmann operator around $M(V) = (2\pi)^{-3/2} e^{-|V|^2/2}$, which is self-adjoint, positive definite, and invertible on $(\ker L)^\perp$.

**Theorem (Chapman–Enskog, 1916–1917; Saint-Raymond).**

1. (First-order correction.) After eliminating $\partial_t (\rho, u, T)$ via the zeroth-order Euler equations, the order-$\varepsilon^0$ Chapman–Enskog equation becomes

$$
L_{\mathcal{M}} g_1 = -\frac{1}{\sqrt{T}} A(V) \cdot \nabla_x T - B(V) : \nabla_x u,
$$

whose right-hand side lies in $(\ker L_{\mathcal{M}})^\perp$ and therefore admits a unique solution $g_1 \in (\ker L_{\mathcal{M}})^\perp$:

$$
g_1 = -\frac{1}{\sqrt{T}} (L_{\mathcal{M}}^{-1} A) \cdot \nabla_x T - (L_{\mathcal{M}}^{-1} B) : \nabla_x u.
$$

2. (Newtonian viscous stress, Fourier heat flux, and positive transport coefficients.) Substituting $f_\varepsilon = \mathcal{M}(1 + \varepsilon g_1)$ into the pressure tensor and heat flux and using $L_{\mathcal{M}}^{-1} = \rho^{-1} T^{-\gamma/2} L^{-1}$ yields, up to $O(\varepsilon^2)$, the compressible Navier–Stokes–Fourier constitutive laws

$$
P = \rho T I - \varepsilon\, \mu(T)\, \Big(\nabla_x u + (\nabla_x u)^\top - \frac{2}{3}(\nabla_x \cdot u) I\Big),
\qquad
q = -\varepsilon\, \kappa(T)\, \nabla_x T,
$$

with density-independent, strictly positive dynamic shear viscosity $\mu(T) > 0$ and thermal conductivity $\kappa(T) > 0$ given by the quadratic forms

$$
\mu(T) = \frac{T^{1 - \gamma/2}}{10}\, \big\langle L^{-1} B,\, B \big\rangle_{L^2(M)} > 0,
\qquad
\kappa(T) = \frac{T^{1 - \gamma/2}}{3}\, \big\langle L^{-1} A,\, A \big\rangle_{L^2(M)} > 0.
$$

In particular, both $\mu(T)$ and $\kappa(T)$ scale as $\sqrt{T}$ for hard spheres ($\gamma = 1$) and as $T$ for Maxwell molecules ($\gamma = 0$), while the bulk viscosity of an ideal monatomic gas vanishes identically.

## Depends on

- [Chapman–Enskog zeroth-order expansion and compressible Euler equations](chapman-enskog-expansion-and-euler-limit.md): zeroth-order local Maxwellian and compressible Euler equations
- [Linearized Boltzmann operator, kernel, and Grad coercivity](linearized-boltzmann-operator-and-spectral-gap.md): self-adjointness, coercivity, and Fredholm invertibility of $L$ on $(\ker L)^\perp$

## Proof depends on

- [Chapman–Enskog zeroth-order expansion and compressible Euler equations](chapman-enskog-expansion-and-euler-limit.md): elimination of time derivatives of $(\rho, u, T)$ from $\partial_t \mathcal{M} + v\cdot\nabla_x \mathcal{M}$
- [Linearized Boltzmann operator, kernel, and Grad coercivity](linearized-boltzmann-operator-and-spectral-gap.md): positivity of $\langle L^{-1} \phi, \phi \rangle$ on $(\ker L)^\perp$ and $O(3)$ rotational isotropy

## Sources

- S. Chapman and T. G. Cowling, *The Mathematical Theory of Non-Uniform Gases*, 3rd ed., Cambridge University Press, 1970, Chapters 7–9, [ISBN 978-0-521-40844-8](https://www.cambridge.org/9780521408448).
- L. Saint-Raymond, *Hydrodynamic Limits of the Boltzmann Equation*, Lecture Notes in Mathematics 1971, Springer, 2009, §1.3 and §3.2, [doi:10.1007/978-3-540-92847-8](https://doi.org/10.1007/978-3-540-92847-8).
