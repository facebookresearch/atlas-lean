# Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian

The incompressible Navier–Stokes scaling is posed for renormalized Boltzmann solutions relative to a fixed global Maxwellian.

Let

$$
M(v)=(2\pi)^{-3/2}e^{-|v|^2/2},
\qquad
\varepsilon\,\partial_tF_\varepsilon+v\cdot\nabla_xF_\varepsilon
 =\frac1\varepsilon\mathcal B(F_\varepsilon,F_\varepsilon)
$$

on $\mathbb R_+\times\mathbb R_x^3\times\mathbb R_v^3$, with $F_\varepsilon\to M$ as $|x|\to\infty$. A renormalized solution relative to $M$ is a nonnegative

$$
F_\varepsilon\in C\bigl(\mathbb R_+;L^1_{\mathrm{loc}}(\mathbb R_x^3;L^1(\mathbb R_v^3))\bigr)
$$

with finite $H(F_\varepsilon(t)\mid M)$ for $t>0$ such that, for every $\Gamma\in C^1(\mathbb R_+)$ satisfying $\Gamma(0)=0$ and bounded $(1+z)\Gamma'(z)$,

$$
\Gamma'\!\left(\frac{F_\varepsilon}{M}\right)
\mathcal B(F_\varepsilon,F_\varepsilon)
\in L^1_{\mathrm{loc}}(dt\,dx\,dv),
$$

and, for every $\chi\in C_c^\infty(\mathbb R_+\times\mathbb R_x^3\times\mathbb R_v^3)$,

$$
\begin{aligned}
&\int_0^\infty\!\iint
 \Gamma\!\left(\frac{F_\varepsilon}{M}\right)
 (\partial_t\chi+v\cdot\nabla_x\chi)M\,dv\,dx\,dt\\
&\quad+\iint
 \Gamma\!\left(\frac{F_\varepsilon^{\mathrm{in}}}{M}\right)
 \chi(0,x,v)M\,dv\,dx\\
&\quad+\frac1{\varepsilon^2}\int_0^\infty\!\iint
 \Gamma'\!\left(\frac{F_\varepsilon}{M}\right)
 \mathcal B(F_\varepsilon,F_\varepsilon)\chi\,dv\,dx\,dt=0.
\end{aligned}
$$

This definition does not itself impose the relative-entropy inequality; limit theorems below assume that inequality separately.

## Depends on

- [Elastic Boltzmann collision operator](../../../Physics/thermodynamics-and-heat-transfer/boltzmann-equation-and-the-h-theorem/elastic-boltzmann-collision-operator.md): the collision operator and collision kinematics

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, equations (1.13) and (1.16)–(1.19), [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
