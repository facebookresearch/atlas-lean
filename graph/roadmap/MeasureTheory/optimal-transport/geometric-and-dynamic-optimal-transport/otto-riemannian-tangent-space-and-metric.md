# Otto's formal Riemannian tangent space and Wasserstein metric tensor

Otto's calculus equips $(\mathcal{P}_2(\mathbb{R}^d), W_2)$ with a formal infinite-dimensional Riemannian structure whose tangent space at $\mu$ is the $L^2(\mu)$-closure of smooth gradients $\nabla \varphi$ and whose gradient flow of an energy $\mathcal{F}$ is the nonlinear diffusion equation $\partial_t \mu = \nabla \cdot (\mu \nabla \frac{\delta \mathcal{F}}{\delta \mu})$.

Let $\mu \in \mathcal{P}_2(\mathbb{R}^d)$. Guided by the [minimal-norm characterization of $AC^2$ Wasserstein curves](absolutely-continuous-curves-in-wasserstein-space.md), **Otto's tangent space** at $\mu$ is the closed Hilbert subspace

$$
\operatorname{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d) := \overline{\bigl\{ \nabla \varphi : \varphi \in C_c^\infty(\mathbb{R}^d) \bigr\}}^{L^2(\mu; \mathbb{R}^d)},
$$

equipped with the **Otto Riemannian metric tensor** inherited from $L^2(\mu; \mathbb{R}^d)$:

$$
g_\mu(v_1, v_2) := \int_{\mathbb{R}^d} \langle v_1(x), v_2(x) \rangle\, d\mu(x) \qquad \bigl(v_1, v_2 \in \operatorname{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)\bigr).
$$

Equivalently, for infinitesimal density variations $\sigma_i = -\nabla \cdot (\mu \nabla \varphi_i)$ ($i = 1, 2$), $g_\mu(\sigma_1, \sigma_2) = \int_{\mathbb{R}^d} \langle \nabla \varphi_1, \nabla \varphi_2 \rangle\, d\mu$. By the Benamou–Brenier formula, $W_2(\mu_0, \mu_1)$ is the geodesic distance of $g_\mu$. For a smooth energy functional $\mathcal{F}(\mu)$ with $L^2$-first variation $\frac{\delta \mathcal{F}}{\delta \mu}$, the chain rule $\frac{d}{dt}\mathcal{F}(\mu_t) = \int \langle \nabla \frac{\delta \mathcal{F}}{\delta \mu}(\mu_t), v_t \rangle\, d\mu_t$ identifies the **Wasserstein gradient** as $\operatorname{grad}_{W_2} \mathcal{F}(\mu) = \nabla \frac{\delta \mathcal{F}}{\delta \mu}(\mu) \in \operatorname{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$, so Wasserstein gradient flow reads $\partial_t \mu_t = \nabla \cdot \bigl(\mu_t \nabla \frac{\delta \mathcal{F}}{\delta \mu}(\mu_t)\bigr)$ (recovering the heat equation for Boltzmann entropy and the Fokker–Planck / porous medium equations via the [JKO minimizing-movement scheme](../wasserstein-gradient-flows-and-the-jko-scheme/jko-scheme/tendsto-jko-fokker-planck.md)).

## Depends on

- [Characterization of $AC^2$ curves in Wasserstein space](absolutely-continuous-curves-in-wasserstein-space.md)
- [Benamou–Brenier dynamic fluid formulation of $W_2^2$](benamou-brenier-dynamic-formulation.md)

## Proof depends on

None.

## Sources

- F. Otto, [*The geometry of dissipative evolution equations: the porous medium equation*](https://doi.org/10.1081/PDE-100002243), Comm. Partial Differential Equations 26(1–2) (2001), 101–174: Section 4.
- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 8, Definition 8.4.1 and Section 8.5.
- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer, 2009: Chapter 15.
