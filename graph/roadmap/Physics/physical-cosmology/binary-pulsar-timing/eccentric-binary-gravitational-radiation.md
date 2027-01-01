# Gravitational radiation from an eccentric Keplerian binary

Averaged over one orbit, two point masses on a Keplerian ellipse of semimajor axis $a$ and eccentricity $e$ radiate energy and angular momentum at the circular-orbit rates multiplied by the Peters–Mathews enhancement factors $f(e) = (1 + \tfrac{73}{24}e^2 + \tfrac{37}{96}e^4)(1 - e^2)^{-7/2}$ and $g(e) = (1 + \tfrac78 e^2)(1 - e^2)^{-2}$.

Let $G, c > 0$, $m_1, m_2 > 0$, $M = m_1 + m_2$, $\mu = m_1 m_2 / M$, $a > 0$ and $0 \le e < 1$. Let $x(t)$ be the relative position on the Keplerian ellipse of semimajor axis $a$ and eccentricity $e$ in the plane $x_3 = 0$, with mean motion $n = \sqrt{GM/a^3}$ and period $P_b = 2\pi/n$, and let $I_{ij} = \mu\, x_i x_j$, with trace-free part $I^{\mathrm{TF}}_{ij}$. Write $\langle\cdot\rangle$ for the time average over one period, and let $E$ and $\vec L$ be the orbital energy and angular momentum. Assume the orbit-averaged balance equations of the quadrupole formalism for a slowly moving, weakly gravitating source,

$$
\Big\langle \frac{dE}{dt} \Big\rangle = -\frac{G}{5c^5} \Big\langle \dddot{I}^{\mathrm{TF}}_{ij}\, \dddot{I}^{\mathrm{TF}}_{ij} \Big\rangle, \qquad \Big\langle \frac{dL_i}{dt} \Big\rangle = -\frac{2G}{5c^5}\, \epsilon_{ijk} \Big\langle \ddot{I}^{\mathrm{TF}}_{jl}\, \dddot{I}^{\mathrm{TF}}_{kl} \Big\rangle ,
$$

whose right-hand sides are minus the averaged energy and angular-momentum fluxes carried by the radiation. Then:

1. The orbit-averaged rate of change of the orbital energy, the negative of the orbit-averaged luminosity, is

    $$
    \Big\langle \frac{dE}{dt} \Big\rangle = -\frac{32}{5} \frac{G^4 \mu^2 M^3}{c^5 a^5}\, f(e), \qquad f(e) = \frac{1 + \frac{73}{24} e^2 + \frac{37}{96} e^4}{(1 - e^2)^{7/2}} .
    $$

2. The orbit-averaged angular-momentum loss is a vector along the orbital normal, with magnitude

    $$
    \Big| \Big\langle \frac{d\vec L}{dt} \Big\rangle \Big| = \frac{32}{5} \frac{G^{7/2} \mu^2 M^{5/2}}{c^5 a^{7/2}}\, g(e), \qquad g(e) = \frac{1 + \frac78 e^2}{(1 - e^2)^2} ,
    $$

    directed opposite to the orbital angular momentum.

3. $f(0) = g(0) = 1$, so at $e = 0$ both reduce to the [quadrupole luminosity of a circular binary](../binary-black-hole-coalescence/quadrupole-luminosity-of-a-circular-binary.md) and its angular-momentum loss. Both $f$ and $g$ are strictly increasing on $[0, 1)$ and tend to $\infty$ as $e \to 1$.

Since $\mu^2 M^3 = m_1^2 m_2^2 M$, part 1 is the formula $\tfrac{32}{5} G^4 m_1^2 m_2^2 (m_1 + m_2)\, f(e) / (c^5 a^5)$ of Peters and Mathews. For PSR B1913+16, $e = 0.617134$ gives $f(e) \approx 11.86$ (at $e = 0.617$, $f \approx 11.84$).

## Depends on

- [Plane gravitational waves in linearized gravity](../plane-gravitational-waves-in-linearized-gravity.md): the linearized theory whose quadrupole balance equations are assumed
- [Quadrupole luminosity of a circular binary](../binary-black-hole-coalescence/quadrupole-luminosity-of-a-circular-binary.md): the circular-orbit rates that part 3 identifies as the case $e = 0$

## Proof depends on

- [Quadrupole luminosity of a circular binary](../binary-black-hole-coalescence/quadrupole-luminosity-of-a-circular-binary.md): the circular luminosity and angular-momentum loss compared in part 3

## Expansion

This node is to be broken down, for the same reason as the circular case: the quadrupole balance equations are hypotheses whose derivation needs linearized-gravity pages (the retarded solution in Lorenz gauge, the slow-motion expansion, the transverse-traceless projection and the Isaacson stress–energy). Given them, the proof is a computation: write $r = a(1 - e^2)/(1 + e\cos\varphi)$ and $\dot\varphi = \sqrt{GMa(1 - e^2)}/r^2$, differentiate $I_{ij}$ three times along the orbit as functions of $\varphi$, and average with $dt = d\varphi / \dot\varphi$; the averages reduce to integrals of polynomials in $\cos\varphi$ over $(1 + e\cos\varphi)^{k}$, which give the factors. Part 3 is immediate from the closed forms. The assumed balance equations are Blanchet's Eqs. (4), (5) and (9), with $Q_{ij} = I^{\mathrm{TF}}_{ij}$ for two point masses. For the leading energy flux, Blanchet's Eqs. (356) and (357a) give $\langle\mathcal F\rangle = (32c^5/5G)\,\nu^2 x^5 I_0$ with $I_0 = (1 + \tfrac{73}{24}e_t^2 + \tfrac{37}{96}e_t^4)(1 - e_t^2)^{-7/2}$; at Newtonian order, with $x = GM/(c^2 a)$, $e_t = e$ and $\nu = \mu/M$, this is the prefactor and $f(e)$ of part 1. For the leading angular-momentum flux, Arun et al. give $(4/5)c^2 M\nu^2 x^{7/2} H_N$ with $H_N=(8+7e_t^2)/(1-e_t^2)^2$ (Eqs. (4.10)–(4.11a)), and state its Newtonian part as $(32/5)c^2\nu^2 M x^{7/2}\tilde f(e)$ with $\tilde f(e) = (1 + \tfrac78 e^2)(1 - e^2)^{-2}$ and $x = GM/(c^2 a)$ at that order (Eqs. (5.22)–(5.23)): this gives exactly the prefactor and $g(e)$ of part 2. These fluxes are carried away by the radiation, so the orbital change has the opposite sign. Peters' thesis, Chapter V.B, Eqs. (5.32)–(5.33), gives the same factor as $k(e)$ with $c=1$. The energy enhancement in part 1 is the Peters–Mathews factor. As a consistency check only, not as a source, a direct numerical orbit average of the two quadrupole expressions at $e = 0$, $0.3$ and $0.617$ agrees with $f(e)$ and $g(e)$ to within $2 \times 10^{-4}$ relative error.

- For an integrable observable $F$ over one Newtonian orbit, use the eccentric anomaly $u$ measured from periastron. Differentiating Kepler's equation for the mean anomaly $nt=u-e\sin u$ gives $n\,dt=(1-e\cos u)\,du$. Since $P_b=2\pi/n$, the average is $\langle F\rangle=\frac{1}{2\pi}\int_0^{2\pi} F(t(u))(1-e\cos u)\,du$ (Arun et al., 2009, arXiv:0908.3854v2, §IV, Eq. (4.2)).
- Prove that for every integer $N\ge1$, $\int_0^{2\pi}\sin u\,(1-e\cos u)^{-N}\,du=0$: the reflection $u\mapsto2\pi-u$ changes the sign of the integrand. The cited flux calculation uses only $2\le N\le10$ (Arun et al., 2009, arXiv:0908.3854v2, §IV, Eq. (4.3)).
- Prove that for every integer $N\ge1$, $\frac{1}{2\pi}\int_0^{2\pi}(1-e\cos u)^{-N}\,du=\frac{(-1)^{N-1}}{(N-1)!}\,\frac{d^{N-1}}{dy^{N-1}}\bigl(y^2-e^2\bigr)^{-1/2}\Big|_{y=1}$: differentiate $\frac{1}{2\pi}\int_0^{2\pi}(y-e\cos u)^{-1}\,du=(y^2-e^2)^{-1/2}$, valid for $y>e$, $N-1$ times in $y$. The cited flux calculation uses only $2\le N\le10$ (Arun et al., 2009, arXiv:0908.3854v2, §IV, Eq. (4.4)).

## Sources

- K. G. Arun, L. Blanchet, B. R. Iyer and S. Sinha, “Third post-Newtonian angular momentum flux and the secular evolution of orbital elements for inspiralling compact binaries in quasi-elliptical orbits”, *Physical Review D* 80 (2009), 124018. [doi:10.1103/PhysRevD.80.124018](https://doi.org/10.1103/PhysRevD.80.124018); [author version, arXiv:0908.3854v2](https://arxiv.org/abs/0908.3854v2), Eq. (2.1), §IV, Eqs. (4.9)–(4.11a), p. 17, and §V, Eqs. (5.22)–(5.23), p. 25, for the orbit-averaged radiated angular momentum at Newtonian order (the source of part 2).
- P. C. Peters and J. Mathews, "Gravitational Radiation from Point Masses in a Keplerian Orbit", *Physical Review* 131 (1963), 435–440. [doi:10.1103/PhysRev.131.435](https://doi.org/10.1103/PhysRev.131.435)
- P. C. Peters, "Gravitational Radiation and the Motion of Two Point Masses", *Physical Review* 136 (1964), B1224–B1232. [doi:10.1103/PhysRev.136.B1224](https://doi.org/10.1103/PhysRev.136.B1224)
- P. C. Peters, *Gravitational Radiation and the Motion of Two Point Masses*, PhD thesis, California Institute of Technology, 1964, Chapter V.B ("Angular Momentum Radiation"), thesis page 99, eqs. (5.32) and (5.33) (the orbit-averaged angular-momentum loss and its enhancement factor). [doi:10.7907/RRA4-1W07](https://doi.org/10.7907/RRA4-1W07)
- K. S. Thorne, "Multipole expansions of gravitational radiation", *Reviews of Modern Physics* 52 (1980), 299–339. [doi:10.1103/RevModPhys.52.299](https://doi.org/10.1103/RevModPhys.52.299)
- L. Blanchet, "Gravitational Radiation from Post-Newtonian Sources and Inspiralling Compact Binaries", *Living Reviews in Relativity* 17 (2014), 2. [doi:10.12942/lrr-2014-2](https://doi.org/10.12942/lrr-2014-2); [arXiv:1310.1528v2](https://arxiv.org/abs/1310.1528v2), §1.2, Eqs. (4), (5) and (9), pp. 9–10 (quadrupole energy and angular-momentum fluxes and the averaged balance equations), and §10.3, Eqs. (356) and (357a), p. 137 (the orbit-averaged energy flux; its Newtonian term is part 1).
- arXiv:0908.3854v2 (2009), read; published as K. G. Arun, L. Blanchet, B. R. Iyer and S. Sinha, Phys. Rev. D 80 (2009), 124018.
