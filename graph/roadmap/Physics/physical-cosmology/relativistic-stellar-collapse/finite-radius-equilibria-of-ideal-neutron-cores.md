# Finite-radius Oppenheimer–Volkoff sequence for an ideal neutron gas

Work in geometric units $G=c=1$ with a static, spherically symmetric, isotropic perfect fluid. Its matter is a cold ideal gas of neutrons of rest mass $\mu>0$ with reduced Planck constant $\hbar>0$. Use the pressure $p(t)$ and total energy density $\varepsilon(t)$ of that gas, including rest energy. The parameter $t=4\operatorname{arsinh}(p_F/\mu)$ measures the local Fermi momentum $p_F$.

For every finite central parameter $t_0>0$ there is a unique finite surface radius $R>0$ and a unique pair of continuously differentiable functions $m,t$ on $0<r<R$ satisfying

$$
\frac{dm}{dr}=4\pi r^2\varepsilon(t),\qquad
\frac{d}{dr}p(t)=-\frac{(\varepsilon(t)+p(t))(m+4\pi r^3p(t))}{r(r-2m)}.
$$

Here $r$ is areal radius, $m$ the enclosed gravitational mass, and the required centre, interior and surface conditions are

$$
\lim_{r\downarrow0}(m(r),t(r))=(0,t_0),\qquad
t(r)>0,\quad 2m(r)<r\quad(0<r<R),\qquad
\lim_{r\uparrow R}t(r)=0.
$$

The surface is the first zero of pressure by continuous extension. The mass $M(t_0)=\lim_{r\uparrow R}m(r)$ is finite, and $2m(r)/r<8/9$ for every $0<r<R$. Uniqueness is for fixed central parameter, not fixed mass.

## Remarks

The source's claims beyond the statement above.

Oppenheimer and Volkoff (1939, abstract, p. 374) studied this cold free-neutron model and report no static equilibrium solution above about $3M_\odot/4$, where $M_\odot$ is the solar mass. Oppenheimer and Snyder (1939, §I, p. 455) summarize the result as about $0.7\,M_\odot$. These are historical numerical estimates, not a certified maximum or a stability theorem.

For comparison, Antoniadis et al. (2013, abstract) report a pulsar mass of $(2.01\pm0.04)M_\odot$, and Fonseca et al. (2021, abstract) report $(2.08\pm0.07)M_\odot$ for PSR J0740+6620 at $68.3\%$ credibility. The numerical estimate for noninteracting neutrons is not a bound for arbitrary stellar matter.

## Depends on

- [Equation of state of a cold ideal neutron gas](ideal-neutron-gas-equation-of-state.md)

## Proof depends on

- [Low-density adiabatic index of the cold neutron gas](low-density-adiabatic-index-of-the-cold-neutron-gas.md)
- [Regular-centre solutions of the Tolman–Oppenheimer–Volkoff equations](../../astrophysics/compact-stars/regular-centre-solution-of-the-tov-equations.md)
- [Tolman–Oppenheimer–Volkoff stars with stiff low-density matter have finite radius](../../astrophysics/compact-stars/tov-stars-with-stiff-low-density-matter-have-finite-radius.md)
- [Local Buchdahl bound for Tolman–Oppenheimer–Volkoff stars](../../astrophysics/compact-stars/local-buchdahl-bound-for-tov-stars.md)

## Sources

- E. Chávez Nambo and O. Sarbach, [*Static spherical perfect fluid stars with finite radius in general relativity: a review*](https://arxiv.org/pdf/2010.02859v2#page=11), *Revista Mexicana de Física E* 18 (2021), 020208, arXiv:2010.02859v2, §II.C, (35), (39); §II.E, (47)–(55); §III, Theorem 2; §IV, cases (a.1), (a.2) and (b) on p. 12, Theorems 3–4; and §VI, p. 17, for the regular solution, its extension to zero pressure, finite mass and interior compactness. Appendix B, (B25)–(B26), identifies the matter model.
- J. R. Oppenheimer and G. M. Volkoff, [*On Massive Neutron Cores*](https://doi.org/10.1103/PhysRev.55.374), *Phys. Rev.* 55 (1939), 374–381, abstract, p. 374, for the numerical comparison.
- J. R. Oppenheimer and H. Snyder, [*On Continued Gravitational Contraction*](https://doi.org/10.1103/PhysRev.56.455), *Phys. Rev.* 56 (1939), p. 455, §I, first paragraph and footnote 1, for the rounded comparison.
- R. C. Tolman, [*Static Solutions of Einstein's Field Equations for Spheres of Fluid*](https://doi.org/10.1103/PhysRev.55.364), *Phys. Rev.* 55 (1939), pp. 364–373 (not read; unverified).
- J. Antoniadis et al., [*A Massive Pulsar in a Compact Relativistic Binary*](https://arxiv.org/abs/1304.6875v1), *Science* 340 (2013), 1233232, arXiv:1304.6875v1, abstract.
- E. Fonseca et al., [*Refined Mass and Geometric Measurements of the High-Mass PSR J0740+6620*](https://arxiv.org/abs/2104.00880v2), *Astrophys. J. Lett.* 915 (2021), L12, arXiv:2104.00880v2, abstract.
