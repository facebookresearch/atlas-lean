# Navier–Stokes–Fourier weak and Leray solutions

The incompressible Navier–Stokes–Fourier system on $\mathbb R^3$ couples a divergence-free velocity field to an advected, diffusing temperature fluctuation:

$$
\nabla_x\cdot u=0,
\qquad
\partial_tu+u\cdot\nabla_xu+\nabla_xp=\nu\Delta_xu,
\qquad
\partial_t\theta+\nabla_x\cdot(u\theta)=\kappa\Delta_x\theta.
$$

Put

$$
H=\{u\in L^2(\mathbb R^3;\mathbb R^3):\nabla_x\cdot u=0\},
\qquad
V=H\cap H^1(\mathbb R^3;\mathbb R^3).
$$

For $u^{\mathrm{in}}\in H$ and $\theta^{\mathrm{in}}\in L^2(\mathbb R^3)$, a weak solution is a pair $(u,\theta)$ in which

$$
u\in C(\mathbb R_+;w\text{-}H)\cap L^2_{\mathrm{loc}}(\mathbb R_+;V),
\qquad
\nabla_xu\in L^2(\mathbb R_+\times\mathbb R^3),
$$

satisfies

$$
\int_0^\infty\!\!\int_{\mathbb R^3}
 \bigl(u\cdot\partial_t\chi+u^{\otimes2}:\nabla_x\chi\bigr)\,dx\,dt
 +\int_{\mathbb R^3}u^{\mathrm{in}}\cdot\chi(0,\cdot)\,dx
 =\nu\int_0^\infty\!\!\int_{\mathbb R^3}\nabla_xu:\nabla_x\chi\,dx\,dt
$$

for every divergence-free $\chi\in C_c^\infty(\mathbb R_+\times\mathbb R^3;\mathbb R^3)$, and $\theta$ solves the displayed drift-diffusion equation distributionally with initial value $\theta^{\mathrm{in}}$. A Leray solution also satisfies, for every $t>0$,

$$
\frac12\int_{\mathbb R^3}\left(|u(t)|^2+\frac52\theta(t)^2\right)dx
 +\int_0^t\!\int_{\mathbb R^3}
 \left(\nu|\nabla u|^2+\frac52\kappa|\nabla\theta|^2\right)dx\,ds
 \le
\frac12\int_{\mathbb R^3}\left(|u^{\mathrm{in}}|^2+\frac52(\theta^{\mathrm{in}})^2\right)dx.
$$

## Depends on

- [Leray projection on $\mathbb R^3$](leray-projection-on-r3.md): the divergence-free velocity space and projected momentum equation

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, §§1.2–1.3 and equations (1.25)–(1.32), [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
