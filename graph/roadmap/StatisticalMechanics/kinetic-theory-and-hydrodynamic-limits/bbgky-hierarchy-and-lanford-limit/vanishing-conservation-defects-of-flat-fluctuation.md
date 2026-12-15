# Vanishing conservation defects of the flat fluctuation

Although renormalized Boltzmann solutions need not conserve momentum and energy exactly, their flat fluctuations satisfy all collision-invariant conservation laws asymptotically in the incompressible limit.

For $C>0$, let

$$
\Upsilon_C=\{\gamma\in\Upsilon:\|\gamma'\|_{L^\infty}\le C\},
\qquad
T\gamma=1-(1-\gamma)^2,
\qquad
\widetilde\Upsilon=T\Upsilon_8.
$$

Assume (H1)–(H2), and let $F_\varepsilon$ be renormalized solutions relative to $M$ that satisfy the relative-entropy inequality, with initial data satisfying $H(F_\varepsilon^{\mathrm{in}}\mid M)\le C^{\mathrm{in}}\varepsilon^2$ for all $\varepsilon>0$; write $G_\varepsilon=F_\varepsilon/M=1+\varepsilon g_\varepsilon$.

For $\gamma\in\widetilde\Upsilon$ and every collision invariant

$$
\xi\in\operatorname{span}\{1,v_1,v_2,v_3,|v|^2\},
$$

one has

$$
\partial_t\langle{}^\flat g_\varepsilon\xi\rangle
 +\frac1\varepsilon\nabla_x\cdot\langle v\,{}^\flat g_\varepsilon\xi\rangle
 \longrightarrow0
\quad\text{in }L^1_{\mathrm{loc}}(\mathbb R_+\times\mathbb R^3).
$$

## Depends on

- [Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian](navier-stokes-scaled-renormalized-solutions-relative-to-maxwellian.md): the solution family and the relative-entropy inequality
- [Flat-sharp decomposition of Boltzmann fluctuations](flat-sharp-decomposition-of-fluctuations.md): $\Upsilon$ and the flat fluctuation
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): (H1)–(H2) and $\langle\cdot\rangle$

## Proof depends on

- [Classification of elastic collision invariants](../boltzmann-theory-and-chapman-enskog/classification-of-elastic-collision-invariants.md): each listed $\xi$ is a collision invariant, so the collision term cancels
- [Entropy controls for the flat-sharp decomposition](entropy-controls-for-flat-sharp-decomposition.md): Propositions 2.1–2.2
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): entropy-dissipation, sharp-tail, and collision-integrand estimates used in Proposition 4.1

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, equations (4.1)–(4.4) and Proposition 4.1, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
