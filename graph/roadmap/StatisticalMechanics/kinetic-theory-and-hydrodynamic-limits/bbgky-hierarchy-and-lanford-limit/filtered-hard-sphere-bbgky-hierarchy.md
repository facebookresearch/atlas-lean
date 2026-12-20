# Filtered hard-sphere BBGKY hierarchy

Let $F_N(t)=(f_N^{(s)}(t))_{1\le s\le N}$ solve the hard-sphere BBGKY hierarchy, let $\mathbf T(t)$ act componentwise by the hard-sphere flow $T_s(t)$, and define the total collision operator by

$$
(\mathbf C_NG_N)_s=\widehat{\mathcal C}_{s,s+1}g_{s+1},
\qquad
\widehat{\mathcal C}_{s,s+1}=(N-s)\varepsilon^{d-1}\mathcal C_{s,s+1}^{\varepsilon},
$$

where $\mathcal C_{s,s+1}^{\varepsilon}$ is the unscaled gain-minus-loss operator of the BBGKY page and $(\mathbf C_NG_N)_N=0$. The *filtered hierarchy* is

$$
G_N(t)=\bigl(T_s(-t)f_N^{(s)}(t)\bigr)_{1\le s\le N}.
$$

It satisfies the rigorous integral equation

$$
G_N(t)=F_N(0)+\int_0^t
\mathbf T(-\tau)\mathbf C_N\mathbf T(\tau)G_N(\tau)\,d\tau.
$$

Filtering combines each boundary collision integral with the transport direction that supplies its missing coordinate; the resulting integrand is defined almost everywhere in time and phase space. Recover $F_N(t)=\mathbf T(t)G_N(t)$.

## Depends on

- [BBGKY hierarchy for hard-sphere marginals](bbgky-hierarchy-for-hard-spheres.md): unscaled collision operator and hard-sphere hierarchy
- [Hard-sphere N-particle flow and s-particle marginals](hard-sphere-dynamics-and-marginals.md): componentwise transport $T_s$

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, official revised Chapter 5, §5.1 and equation (5.1.1), <https://ems.press/content/book-files/23154>; microscopic operators as in Chapter 4, §4.3 of arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
