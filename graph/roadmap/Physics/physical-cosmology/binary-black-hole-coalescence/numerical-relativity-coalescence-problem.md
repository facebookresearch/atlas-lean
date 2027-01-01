# Numerical-relativity coalescence problem for two black holes

The merger of two black holes has no closed-form description. It is posed as an initial-boundary value problem for the vacuum Einstein equations: constraint-satisfying data for two black holes on a quasi-circular orbit, a gauge and evolution formulation, a treatment of the outer boundary and of the black-hole interiors, and an extraction procedure that turns the computed spacetime into a waveform at null infinity.

Work in units $G = c = 1$. The *binary black-hole coalescence problem* with parameters $(m_1, m_2, \vec S_1, \vec S_2)$ and initial separation $d$ consists of the following data and requirements.

1. **Field equations.** A globally hyperbolic Lorentzian 4-manifold $(\mathcal{V}, g)$ with $\mathrm{Ric}(g) = 0$, the maximal globally hyperbolic development of the initial data below.
2. **Initial data.** A Riemannian 3-manifold $(\Sigma, \gamma)$ and a symmetric tensor $K$ on it satisfying the Hamiltonian and momentum constraints

    $$
    R(\gamma) + (\operatorname{tr}_\gamma K)^2 - |K|_\gamma^2 = 0, \qquad D^j\big(K_{ij} - \gamma_{ij} \operatorname{tr}_\gamma K\big) = 0 ,
    $$

    asymptotically flat with finite ADM energy, momentum and angular momentum, and containing two marginally outer trapped surfaces whose Christodoulou masses and spins approximate $(m_j, \vec S_j)$. One standard choice is puncture data: a conformally flat metric with Bowen–York extrinsic curvature on $\mathbb{R}^3$ minus two points, $\Sigma$ having two extra asymptotically flat ends (Bowen and York; Brandt and Brügmann). The orbital parameters of the data are chosen so that the orbit is quasi-circular; that choice is part of the problem's data.

3. **Gauge and evolution system.** A choice of gauge and of a formulation of the vacuum Einstein equations as evolution equations, for example generalized harmonic coordinates $\Box_g x^\mu = H^\mu$ (Pretorius), or the BSSN formulation with moving-puncture gauge conditions (Campanelli, Lousto, Marronetti and Zlochower; Baker et al.).
4. **Boundaries.** A boundary treatment at the outer edge of the computational domain, and a treatment of the black-hole interiors: excision of a region inside each hole, or evolution of puncture data without excision (Campanelli, Lousto, Marronetti and Zlochower; Baker et al.).
5. **Extraction and frame.** On a worldtube of coordinate spheres $s = \text{const}$, with areal radius $r = (A/4\pi)^{1/2}$ where $A$ is the area of the sphere, take the normalized null tetrad $(l, n, m, \bar m)$ of Bishop and Rezzolla, built from the hypersurface normal and an orthonormal triad adapted to those spheres ($l \cdot n = -1$, $m \cdot \bar m = 1$, all other products zero), and the Weyl scalar $\Psi_4 = -C_{abcd}\, n^a \bar m^b n^c \bar m^d$. In an asymptotically inertial frame at future null infinity, fix retarded time $u$ and angles $\Omega=(\theta,\varphi)$ when taking $r\to\infty$. Define $\mathfrak h(u,\Omega)=\lim_{r\to\infty}r(h_+-i h_\times)$ and $\psi(u,\Omega)=\lim_{r\to\infty}r\Psi_4$. In this convention $\psi=\partial_u^2\mathfrak h$. The waveform is obtained by extrapolation at fixed $u$ or by Cauchy-characteristic extraction and decomposed into spin-weight $-2$ spherical harmonics, $\mathfrak h=\sum_{\ell m}\mathfrak h_{\ell m}(u)\,{}_{-2}Y_{\ell m}(\Omega)$. With the integration constant chosen so that the news vanishes in the remote past, the energy radiated over $[u_1,u_2]$ is $E_{\mathrm{rad}}=\frac{1}{16\pi}\int_{u_1}^{u_2}\oint\big|\int_{-\infty}^{u}\psi(u',\Omega)\,du'\big|^2\,d\Omega\,du$ when these integrals exist. The time origin, phase, polarization angle, integration constants for the strain, and asymptotic (BMS) frame must be specified.

The outputs are the modes $\mathfrak h_{\ell m}(u)$, the radiated energy and linear momentum, and the remnant's mass and spin, read from its apparent horizon or from the late-time ringdown, each with an error estimate from resolution, extraction radius and initial-data contamination.

## Depends on


- [Einstein field equation with matter and cosmological constant](../general-relativity-foundations/einstein-equation-with-matter.md): the field equation of item 1, here in its vacuum case $\mathrm{Ric}(g) = 0$ with $\Lambda = 0$ and $T = 0$
- [Choquet-Bruhat–Geroch maximal globally hyperbolic development](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/choquet-bruhat-geroch-maximal-globally-hyperbolic-development.md)
- [Vacuum Einstein constraint equations on a spacelike slice](../../relativity-and-mathematical-physics/causal-hierarchy-and-einstein-cauchy-problem/einstein-constraint-equations.md)
- [Asymptotically flat manifolds and ADM mass](../../relativity-and-mathematical-physics/positive-mass-and-black-hole-stability/asymptotically-flat-initial-data-and-adm-mass.md)
- [Maximal conformally flat vacuum constraint system](maximal-vacuum-conformal-constraints.md)
- [Bowen–York conformal extrinsic curvature](bowen-york-conformal-curvature.md)
- [Brandt–Brügmann puncture Hamiltonian problem](puncture-hamiltonian-problem.md)
- [Newman–Penrose scalar Ψ₄ in a sphere-adapted tetrad](newman-penrose-psi-four.md)

## Proof depends on

None.

## Expansion

The maximal globally hyperbolic development does not by itself guarantee a global waveform or late-time convergence to Kerr. For specified binary initial data, waveforms are computed numerically.

The initial-data definitions specify the maximal conformally flat vacuum ansatz, the Bowen–York tensor, and the puncture Hamiltonian problem. Separate steps are the conformal method beyond that specialization, verification that the Bowen–York tensor and its superposition solve the flat momentum constraint, and puncture solvability and the asymptotically flat ends. On the evolution side, separate local well-posedness for the vacuum Einstein equations in harmonic gauge from propagation of the constraints under the evolution.

The sphere-adapted scalar definition fixes the curvature contraction. The far-zone relation to transverse-traceless strain, including the connection to plane gravitational waves in linearized gravity, is a separate step. So are the outgoing energy and linear-momentum flux formulas. For numerical evolutions, specify convergence diagnostics and how the error budget accounts for resolution, extraction radius, and contamination from the initial data.

The outputs feed the [radiated energy balance](radiated-energy-and-remnant-mass-bound.md) and the [ringdown model](damped-kerr-ringdown-model.md). The strong-field input regime begins where the [leading-order chirp](leading-order-quadrupole-chirp.md) ceases to apply.

## Sources

- Y. Fourès-Bruhat, "Théorème d'existence pour certains systèmes d'équations aux dérivées partielles non linéaires", *Acta Mathematica* 88 (1952), 141–225. [doi:10.1007/BF02392131](https://doi.org/10.1007/BF02392131)
- Y. Choquet-Bruhat and R. Geroch, "Global aspects of the Cauchy problem in general relativity", *Communications in Mathematical Physics* 14 (1969), 329–335. [doi:10.1007/BF01645389](https://doi.org/10.1007/BF01645389)
- J. M. Bowen and J. W. York, "Time-asymmetric initial data for black holes and black-hole collisions", *Physical Review D* 21 (1980), 2047–2056. [doi:10.1103/PhysRevD.21.2047](https://doi.org/10.1103/PhysRevD.21.2047)
- S. Brandt and B. Brügmann, "A Simple Construction of Initial Data for Multiple Black Holes", *Physical Review Letters* 78 (1997), 3606–3609. [doi:10.1103/PhysRevLett.78.3606](https://doi.org/10.1103/PhysRevLett.78.3606)
- F. Pretorius, "Evolution of Binary Black-Hole Spacetimes", *Physical Review Letters* 95 (2005), 121101. [doi:10.1103/PhysRevLett.95.121101](https://doi.org/10.1103/PhysRevLett.95.121101)
- M. Campanelli, C. O. Lousto, P. Marronetti and Y. Zlochower, "Accurate Evolutions of Orbiting Black-Hole Binaries without Excision", *Physical Review Letters* 96 (2006), 111101. [doi:10.1103/PhysRevLett.96.111101](https://doi.org/10.1103/PhysRevLett.96.111101)
- J. G. Baker et al., "Gravitational-Wave Extraction from an Inspiraling Configuration of Merging Black Holes", *Physical Review Letters* 96 (2006), 111102. [doi:10.1103/PhysRevLett.96.111102](https://doi.org/10.1103/PhysRevLett.96.111102)
- N. T. Bishop and L. Rezzolla, "Extraction of gravitational waves in numerical relativity", *Living Reviews in Relativity* 19 (2016), 2. [doi:10.1007/s41114-016-0001-9](https://doi.org/10.1007/s41114-016-0001-9); [arXiv:1606.02532v2](https://arxiv.org/abs/1606.02532v2), §3.3, Eqs. (95)–(97) (null tetrad and its normalization), (102) (sign of $\Psi_4$), (103) ($\Psi_4 = \partial_t^2(h_+ - i h_\times)$), (105) (spin-weight $-2$ decomposition), pp. 22–24; (94) and (107) (coordinate radius $s$ and areal radius $r = (A/4\pi)^{1/2}$), pp. 22 and 25; §3.3.2, Eqs. (108)–(110) (retarded time $t_*$ and extrapolation of $r\psi_4$ at fixed $t_*$), pp. 25–26; §3.3.3, Eq. (117) (energy flux with $1/16\pi$), p. 27; §§6–7 (characteristic extraction).
