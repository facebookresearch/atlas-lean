# Projected convection-flux limit for flat Boltzmann fluctuations

The quadratic kinetic fluxes converge in the divergence-free weak formulation, after acoustic cancellation, to the nonlinear convection terms of the incompressible Navier–Stokes–Fourier system.

Assume (H1)–(H2), and let $F_\varepsilon$ be renormalized solutions relative to $M$ that satisfy the relative-entropy inequality, with initial data satisfying $H(F_\varepsilon^{\mathrm{in}}\mid M)\le C^{\mathrm{in}}\varepsilon^2$ for all $\varepsilon>0$; write $G_\varepsilon=F_\varepsilon/M=1+\varepsilon g_\varepsilon$.

Fix $\gamma\in\widetilde\Upsilon$ and a sequence $\varepsilon_n\to0$ along which ${}^\flat g_{\varepsilon_n}\to g$ weakly-$*$ in $L^\infty_t(L^2(M\,dv\,dx))$ and $\gamma(G_{\varepsilon_n})q_{\varepsilon_n}\to q$ weakly in $L^1_{\mathrm{loc}}(dt\,dx;L^1((1+|v|^2)\,d\mu))$, with $q_\varepsilon$ as on the compactness node; by that node,

$$
g=\rho+u\cdot v+\theta\frac{|v|^2-3}{2},
\qquad
\nabla_x\cdot u=0,
\qquad
\rho+\theta=0.
$$

All limits below are along $\varepsilon_n$. For every divergence-free test field $\varphi\in C_c^\infty(\mathbb R_+^*\times\mathbb R^3;\mathbb R^3)$,

$$
\int_{\mathbb R_+^*\times\mathbb R^3}
 \langle A\mathcal Q({}^\flat g_\varepsilon,{}^\flat g_\varepsilon)\rangle:
 \nabla_x\varphi\,dt\,dx
 \longrightarrow
\int_{\mathbb R_+^*\times\mathbb R^3}u^{\otimes2}:\nabla_x\varphi\,dt\,dx,
$$

and

$$
\nabla_x\cdot
 \langle B\mathcal Q({}^\flat g_\varepsilon,{}^\flat g_\varepsilon)\rangle
 \longrightarrow
 \frac52\nabla_x\cdot(u\theta)
$$

in distributions on $\mathbb R_+^*\times\mathbb R^3$.

## Depends on

- [Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian](navier-stokes-scaled-renormalized-solutions-relative-to-maxwellian.md): the solution family and the relative-entropy inequality
- [Flat-sharp decomposition of Boltzmann fluctuations](flat-sharp-decomposition-of-fluctuations.md): ${}^\flat g_\varepsilon$
- [Vanishing conservation defects of the flat fluctuation](vanishing-conservation-defects-of-flat-fluctuation.md): the cutoff class $\widetilde\Upsilon$
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): (H1)–(H2), $d\mu$, $\mathcal Q$, $A$, and $B$
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): $q_\varepsilon$, the subsequence, and the limit fields $u,\theta$

## Proof depends on

- [Entropy controls for the flat-sharp decomposition](entropy-controls-for-flat-sharp-decomposition.md): Propositions 2.1–2.2
- [Strong compactness of projected velocity and Boussinesq temperature](strong-compactness-of-projected-velocity-and-boussinesq-temperature.md): Lemma 5.6, used in Corollary 5.7
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): the identity (1.43)
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): relaxation to the local infinitesimal Maxwellian, quadratic flux identification, and Lions–Masmoudi acoustic cancellation

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Proposition 5.2 and Corollary 5.7, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
