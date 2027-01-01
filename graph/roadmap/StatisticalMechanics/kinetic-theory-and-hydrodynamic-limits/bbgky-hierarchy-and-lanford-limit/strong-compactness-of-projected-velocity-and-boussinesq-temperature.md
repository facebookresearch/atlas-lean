# Strong compactness of projected velocity and Boussinesq temperature

The acoustic-free velocity and Boussinesq combination of density and temperature fluctuations converge strongly enough to pass to the nonlinear hydrodynamic limit.

Assume (H1)–(H2), and let $F_\varepsilon$ be renormalized solutions relative to $M$ that satisfy the relative-entropy inequality, with initial data satisfying $H(F_\varepsilon^{\mathrm{in}}\mid M)\le C^{\mathrm{in}}\varepsilon^2$ for all $\varepsilon>0$; write $G_\varepsilon=F_\varepsilon/M=1+\varepsilon g_\varepsilon$.

Fix $\gamma\in\widetilde\Upsilon$ and a sequence $\varepsilon_n\to0$ along which ${}^\flat g_{\varepsilon_n}\to g$ weakly-$*$ in $L^\infty_t(L^2(M\,dv\,dx))$ and $\gamma(G_{\varepsilon_n})q_{\varepsilon_n}\to q$ weakly in $L^1_{\mathrm{loc}}(dt\,dx;L^1((1+|v|^2)\,d\mu))$, with $q_\varepsilon$ as on the compactness node; by that node,

$$
g=\rho+u\cdot v+\theta\frac{|v|^2-3}{2},
\qquad
\nabla_x\cdot u=0,
\qquad
\rho+\theta=0.
$$

All limits below are along $\varepsilon_n$. Set

$$
{}^\flat\rho_\varepsilon=\langle{}^\flat g_\varepsilon\rangle,
\qquad
{}^\flat u_\varepsilon=\langle v\,{}^\flat g_\varepsilon\rangle,
\qquad
{}^\flat\theta_\varepsilon=
\left\langle\left(\frac{|v|^2}{3}-1\right){}^\flat g_\varepsilon\right\rangle.
$$

The $L^\infty_t(L^2(M\,dv\,dx))$ bound above and the Cauchy–Schwarz inequality give ${}^\flat u_\varepsilon\in L^\infty_t(L^2_x)$. Thus $\mathbb P{}^\flat u_\varepsilon$ below is the $L^2_x$ Leray projection at almost every time.

Then

$$
\mathbb P{}^\flat u_\varepsilon\to u,
\qquad
\frac{3{}^\flat\theta_\varepsilon-2{}^\flat\rho_\varepsilon}{5}\to\theta
$$

strongly in $L^2_{\mathrm{loc}}(dt\,dx)$.

## Depends on

- [Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian](navier-stokes-scaled-renormalized-solutions-relative-to-maxwellian.md): the solution family and the relative-entropy inequality
- [Flat-sharp decomposition of Boltzmann fluctuations](flat-sharp-decomposition-of-fluctuations.md): ${}^\flat g_\varepsilon$
- [Vanishing conservation defects of the flat fluctuation](vanishing-conservation-defects-of-flat-fluctuation.md): the cutoff class $\widetilde\Upsilon$
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): (H1)–(H2), $d\mu$, and $\langle\cdot\rangle$
- [Leray projection on $\mathbb R^3$](leray-projection-on-r3.md): the acoustic-free velocity projection
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): $q_\varepsilon$, the subsequence, weak limit, translation compactness, and Boussinesq relation

## Proof depends on

- [Entropy controls for the flat-sharp decomposition](entropy-controls-for-flat-sharp-decomposition.md): Propositions 2.1–2.2
- [Vanishing conservation defects of the flat fluctuation](vanishing-conservation-defects-of-flat-fluctuation.md): time-derivative bounds
- [Diffusive flux limit for flat Boltzmann fluctuations](diffusive-flux-limit-for-flat-boltzmann-fluctuations.md): local flux bounds
- [Compactness and infinitesimal-Maxwellian estimates for the bounded-kernel limit](bgl-compactness-and-infinitesimal-maxwellian-limit.md): Proposition 3.8 and the compactness argument of Lemma 5.6
- [Linearized collision operator, Burnett functions, and transport coefficients](linearized-collision-operator-burnett-functions-and-transport-coefficients.md): Proposition 1.5, the $L^2$-continuity of $\mathcal Q$
- [Aubin–Lions–Simon compactness](../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/parabolic-galerkin-regularity-and-semigroups/aubin-lions-simon-compactness.md): strong compactness from time and space controls

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Lemma 5.6, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
