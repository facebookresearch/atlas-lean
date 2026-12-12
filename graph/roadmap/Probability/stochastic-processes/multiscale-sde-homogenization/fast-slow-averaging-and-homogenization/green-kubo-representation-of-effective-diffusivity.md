# Green–Kubo representation of the homogenized diffusion tensor

For a periodic diffusion with stationary fast process $Y_t$ on $\mathbb{T}^d$, the homogenized diffusion tensor equals the average local diffusivity plus the symmetrized time-integrated cross-correlation of the drift $b(Y_t)$ against the reversed current $J^*(Y_0) = b(Y_0) - 2(\operatorname{div}_\mu a)(Y_0)$.

Let $d \ge 1$, let $b \in C^\infty(\mathbb{T}^d, \mathbb{R}^d)$ and $\sigma \in C^\infty(\mathbb{T}^d, \mathbb{R}^{d \times d})$ with $a := \frac{1}{2}\sigma\sigma^\top$ uniformly elliptic, and let $(Y_t)_{t \ge 0}$ be the stationary diffusion on $\mathbb{T}^d$ with generator $\mathcal{L}_0 = b \cdot \nabla + a : \nabla^2$ and unique smooth strictly positive invariant density $\rho \in C^\infty(\mathbb{T}^d)$ ($\mu(dy) = \rho(y)\,dy$). Define the $\mu$-divergence vector field $(\operatorname{div}_\mu a)_j := \rho^{-1}\sum_{k=1}^d \partial_k(a_{kj} \rho)$ and the associated dual current

$$
J^*(y) := b(y) - 2\, (\operatorname{div}_\mu a)(y)
$$

(equal to $-b^*(y)$, where $b^* = 2\operatorname{div}_\mu a - b$ is the drift of the $L^2(\mu)$-adjoint generator $\mathcal{L}_0^*$). Suppose the centering condition $\int_{\mathbb{T}^d} b(y)\,\mu(dy) = 0$ holds and let $\chi \in C^\infty(\mathbb{T}^d, \mathbb{R}^d)$ be the unique mean-zero periodic solution of $-\mathcal{L}_0 \chi = b$.

**Theorem (Green–Kubo formula).** The stationary semigroup $P_t = e^{t\mathcal{L}_0}$ decays exponentially on mean-zero functions in $L^2(\mathbb{T}^d, \mu)$, so $\chi = \int_0^\infty P_t b\,dt$ converges absolutely in $L^2(\mu)$, and the homogenized diffusion tensor $D_{\mathrm{eff}} = \int_{\mathbb{T}^d} (I_d + \nabla_y \chi) a (I_d + \nabla_y \chi)^\top\, d\mu$ admits the Green–Kubo representation

$$
D_{\mathrm{eff}} = \int_{\mathbb{T}^d} a(y)\, \mu(dy) + \frac{1}{2} \int_0^\infty \Bigl(\mathbb{E}_\mu\bigl[b(Y_t) \otimes J^*(Y_0)\bigr] + \mathbb{E}_\mu\bigl[J^*(Y_0) \otimes b(Y_t)\bigr]\Bigr)\, dt.
$$

In particular:
- for constant diffusivity $a(y) = \kappa I_d$ and divergence-free drift $\nabla \cdot b = 0$ ($\rho \equiv 1$, $\operatorname{div}_\mu a = 0$, $J^* = b$),

$$
D_{\mathrm{eff}} = \kappa I_d + \frac{1}{2} \int_0^\infty \Bigl(\mathbb{E}_\mu\bigl[b(Y_t) \otimes b(Y_0)\bigr] + \mathbb{E}_\mu\bigl[b(Y_0) \otimes b(Y_t)\bigr]\Bigr)\, dt;
$$

- for reversible gradient drift $b = -\nabla V$ with $a = \kappa I_d$ ($\rho = Z^{-1} e^{-V/\kappa}$, $\operatorname{div}_\mu a = b$, $J^* = -b = \nabla V$),

$$
D_{\mathrm{eff}} = \kappa I_d - \int_0^\infty \mathbb{E}_\mu\bigl[\nabla V(Y_t) \otimes \nabla V(Y_0)\bigr]\, dt.
$$

## Depends on

- [Effective drift and homogenized diffusion tensor](effective-drift-and-homogenized-diffusion-tensor.md)
- [Periodic diffusive homogenization invariance principle](periodic-diffusive-homogenization-invariance-principle.md)

## Proof depends on

- [Effective drift and homogenized diffusion tensor](effective-drift-and-homogenized-diffusion-tensor.md)
- [Solvability of the periodic Poisson cell problem on the torus](poisson-cell-problem-on-the-torus.md)

## Sources

- G. A. Pavliotis and A. M. Stuart, *Multiscale Methods: Averaging and Homogenization*, Texts in Applied Mathematics 53, Springer (2008), Chapter 11, Section 11.7.5, [Springer](https://doi.org/10.1007/978-0-387-73829-1).
- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 2, Section 2.2 and Chapter 9, Section 9.4, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
