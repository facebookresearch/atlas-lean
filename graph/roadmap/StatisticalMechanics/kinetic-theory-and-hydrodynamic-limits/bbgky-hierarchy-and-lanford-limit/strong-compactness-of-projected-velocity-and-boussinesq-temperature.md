# Strong compactness of projected velocity and Boussinesq temperature

The acoustic-free velocity and Boussinesq combination of density and temperature fluctuations converge strongly enough to pass to the nonlinear hydrodynamic limit.

Use the renormalized-solution family, collision assumptions, entropy bound, cutoff $\gamma\in\widetilde\Upsilon$, and subsequence of the weak limit theorem. Set

$$
{}^\flat\rho_\varepsilon=\langle{}^\flat g_\varepsilon\rangle,
\qquad
{}^\flat u_\varepsilon=\langle v\,{}^\flat g_\varepsilon\rangle,
\qquad
{}^\flat\theta_\varepsilon=
\left\langle\left(\frac{|v|^2}{3}-1\right){}^\flat g_\varepsilon\right\rangle.
$$

If $u$ and $\theta$ are the fields of the subsequential infinitesimal-Maxwellian limit, then

$$
\mathbb P{}^\flat u_\varepsilon\to u,
\qquad
\frac{3{}^\flat\theta_\varepsilon-2{}^\flat\rho_\varepsilon}{5}\to\theta
$$

strongly in $L^2_{\mathrm{loc}}(dt\,dx)$.

## Depends on

- [Flat-sharp decomposition of Boltzmann fluctuations](flat-sharp-decomposition-of-fluctuations.md): ${}^\flat g_\varepsilon$
- [Vanishing conservation defects of the flat fluctuation](vanishing-conservation-defects-of-flat-fluctuation.md): the cutoff class $\widetilde\Upsilon$
- [Leray projection on $\mathbb R^3$](leray-projection-on-r3.md): the acoustic-free velocity projection
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): the subsequence, weak limit, translation compactness, and Boussinesq relation

## Proof depends on

- [Vanishing conservation defects of the flat fluctuation](vanishing-conservation-defects-of-flat-fluctuation.md): time-derivative bounds
- [Diffusive flux limit for flat Boltzmann fluctuations](diffusive-flux-limit-for-flat-boltzmann-fluctuations.md): local flux bounds
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): Propositions 1.5 and 3.8 and the compactness argument used in Lemma 5.6
- [Aubin–Lions–Simon compactness](../../../Analysis/partial-differential-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md): strong compactness from time and space controls

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Lemma 5.6, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
