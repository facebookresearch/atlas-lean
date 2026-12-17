# Entropy controls for the flat-sharp decomposition

A uniform $O(\varepsilon^2)$ relative-entropy bound gives complementary uniform estimates on the flat and sharp parts of a Boltzmann fluctuation.

Let $F_\varepsilon$ be renormalized solutions relative to $M$ whose initial data satisfy

$$
H(F_\varepsilon^{\mathrm{in}}\mid M)\le C^{\mathrm{in}}\varepsilon^2,
$$

and assume that the solutions satisfy the relative-entropy inequality. For any $\gamma\in\Upsilon$, the associated flat-sharp decomposition obeys

$$
{}^\flat g_\varepsilon=O(1)
\quad\text{in }L_t^\infty L^2(M\,dv\,dx),
\qquad
{}^\sharp g_\varepsilon=O(1)
\quad\text{in }L_t^\infty L^1(M\,dv\,dx).
$$

Moreover,

$$
\varepsilon|{}^\flat g_\varepsilon|\le\frac12,
\qquad
1-\gamma(G_\varepsilon)\le4\varepsilon^2|{}^\sharp g_\varepsilon|,
\qquad
\bigl(1-\gamma(G_\varepsilon)\bigr)G_\varepsilon\le5\varepsilon^2|{}^\sharp g_\varepsilon|.
$$

For every compact $E\subset\mathbb R_+$,

$$
g_\varepsilon\mathbf 1_E(G_\varepsilon)=O(1)
\quad\text{in }L_t^\infty L^2(M\,dv\,dx),
$$

and for every $\lambda>e$,

$$
\left\|\frac1\varepsilon|g_\varepsilon|
  \mathbf 1_{\{G_\varepsilon\ge\lambda\}}\right\|_{L_t^\infty L^1(M\,dv\,dx)}
 \le \frac{C^{\mathrm{in}}}{\log\lambda-1}.
$$

## Depends on

- [Flat-sharp decomposition of Boltzmann fluctuations](flat-sharp-decomposition-of-fluctuations.md): $\Upsilon$ and the flat and sharp parts
- [Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian](navier-stokes-scaled-renormalized-solutions-relative-to-maxwellian.md): the relative-entropy inequality assumed here

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Propositions 2.1–2.2, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
