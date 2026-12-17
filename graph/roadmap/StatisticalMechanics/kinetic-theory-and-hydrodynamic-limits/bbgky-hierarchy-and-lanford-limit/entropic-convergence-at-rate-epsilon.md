# Entropic convergence at rate $\varepsilon$

A family of kinetic fluctuations converges entropically at rate $\varepsilon$ when its weak convergence is accompanied by convergence of the scaled relative entropy to the quadratic Maxwellian norm of the limit.

Let $g_\varepsilon,g\in L^1_{\mathrm{loc}}(M\,dv\,dx)$. The family $g_\varepsilon$ converges to $g$ entropically at rate $\varepsilon\downarrow0$ if

1. $1+\varepsilon g_\varepsilon\ge0$ almost everywhere;
2. $g_\varepsilon\to g$ weakly in $L^1_{\mathrm{loc}}(M\,dv\,dx)$;
3. and

    $$
    \frac1{\varepsilon^2}H\bigl(M(1+\varepsilon g_\varepsilon)\mid M\bigr)
    \longrightarrow
    \frac12\int_{\mathbb R^3}\langle g(x,\cdot)^2\rangle\,dx.
    $$

Here $\langle f\rangle=\int_{\mathbb R^3}f\,M\,dv$.

## Depends on

- [Navier–Stokes-scaled renormalized Boltzmann solutions relative to a Maxwellian](navier-stokes-scaled-renormalized-solutions-relative-to-maxwellian.md): relative entropy about $M$ and the fluctuation normalization

## Sources

- F. Golse and L. Saint-Raymond, "The Navier–Stokes limit of the Boltzmann equation for bounded collision kernels", *Inventiones Mathematicae* 155 (2004), 81–161, Definition 1.7, [author-hosted PDF](https://www.cmls.polytechnique.fr/perso/golse/Articles/FGSaintRaymond2004.pdf), [doi:10.1007/s00222-003-0316-5](https://doi.org/10.1007/s00222-003-0316-5).
