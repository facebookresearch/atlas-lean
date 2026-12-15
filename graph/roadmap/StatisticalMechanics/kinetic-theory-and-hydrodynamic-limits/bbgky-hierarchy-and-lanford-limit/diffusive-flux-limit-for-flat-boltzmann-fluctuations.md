# Diffusive flux limit for flat Boltzmann fluctuations

The non-equilibrium part of the flat kinetic fluctuation converges to the viscous stress and Fourier heat flux determined by the Burnett functions.

Use the renormalized-solution family, collision assumptions, and entropy bound of the weak limit theorem. Fix $\gamma\in\widetilde\Upsilon$ and a subsequence along which the fluctuation converges to

$$
g=\rho+u\cdot v+\theta\frac{|v|^2-3}{2}
$$

as in the compactness node. Let $A,B$ solve the linearized collision equations and let $\nu,\kappa$ be their transport coefficients. Then, along that subsequence,

$$
\frac1\varepsilon\langle(\mathcal LA){}^\flat g_\varepsilon\rangle
 -\langle A\mathcal Q({}^\flat g_\varepsilon,{}^\flat g_\varepsilon)\rangle
 \rightharpoonup
 -\nu\bigl(\nabla_xu+(\nabla_xu)^T\bigr),
$$

and

$$
\frac1\varepsilon\langle(\mathcal LB){}^\flat g_\varepsilon\rangle
 -\langle B\mathcal Q({}^\flat g_\varepsilon,{}^\flat g_\varepsilon)\rangle
 \rightharpoonup
 -\frac52\kappa\nabla_x\theta
$$

weakly in $L^1_{\mathrm{loc}}(dt\,dx)$.

## Depends on

- [Flat-sharp decomposition of Boltzmann fluctuations](flat-sharp-decomposition-of-fluctuations.md): ${}^\flat g_\varepsilon$
- [Vanishing conservation defects of the flat fluctuation](vanishing-conservation-defects-of-flat-fluctuation.md): the cutoff class $\widetilde\Upsilon$
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): $\mathcal L$, $\mathcal Q$, $A$, $B$, $\nu$, and $\kappa$
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): the subsequence and the fields $u,\theta$

## Proof depends on

- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): Theorem 11.1, Proposition 2.3, Corollary 3.5, and Lemma 14.1

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Proposition 5.1, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
