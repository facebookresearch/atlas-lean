# Lieb–Lebowitz thermodynamic limit theorem for quantum Coulomb matter

For neutral quantum matter of fermionic electrons and nuclei confined to balls of growing radius at fixed density, the ground state energy per unit volume converges to a finite limit that is independent of the sequence of balls and convex in the density.

Units and model. Use Hartree atomic units $\hbar=m_e=e=1$. Fix $q\ge1$ electron spin states, a nuclear charge $Z\in\{1,2,3,\dots\}$, a nuclear mass $M > 0$, and a statistics for the nuclei (bosons or fermions with any finite number of spin states). For a ball $\Lambda\subset\mathbb R^3$ and $n\ge1$ nuclei, take $N=nZ$ electrons (neutrality) and

$$H_\Lambda=\sum_{i=1}^{N}-\tfrac12\Delta_{x_i}+\sum_{k=1}^{n}-\tfrac1{2M}\Delta_{R_k}+V_c(x,R),$$

where $V_c$ is the full Coulomb energy (electron–electron, electron–nucleus and nucleus–nucleus terms, nothing cut off), every Laplacian carries Dirichlet boundary conditions on $\Lambda$, and $H_\Lambda$ acts on the subspace of $L^2$ with the prescribed symmetry (antisymmetric in the electron variables with spin), defined as a Friedrichs extension. Let $E(\Lambda,n)=\inf\operatorname{spec}H_\Lambda$.

Theorem. For every $\rho > 0$ there is $e(\rho)\in\mathbb R$ such that for every sequence of balls $\Lambda_j$ with radii $r_j\to\infty$ and integers $n_j$ with $n_j/|\Lambda_j|\to\rho$,

$$\lim_{j\to\infty}\frac{E(\Lambda_j,n_j)}{|\Lambda_j|}=e(\rho).$$

The function $e$ on $(0,\infty)$ is convex.

## Context

Graduate/research. Ruelle's general theory of the thermodynamic limit needs tempered pair potentials, which Coulomb forces are not; Lieb and Lebowitz overcame this using neutrality, Newton's theorem for spherical charge distributions and a packing of balls (the "cheese theorem"). They also proved the corresponding statement for the free energy at positive temperature.

## Depends on

- [Molecular Coulomb Hamiltonian](../../../Chemistry/quantum-chemistry-and-spectroscopy/molecular-hamiltonian-and-born-oppenheimer/molecular-coulomb-hamiltonian.md)

## Proof depends on

- [Dyson–Lenard stability of fermionic Coulomb matter](../../../StatisticalMechanics/quantum-statistical-mechanics/stability-of-matter/fermionic-coulomb-stability.md)

## Expansion

Stability of matter gives $E(\Lambda,n)\ge-C(N+n)$, so $E/|\Lambda|$ is bounded below along the sequence; an upper bound comes from trial states. The key step is approximate subadditivity: fill a large ball with smaller balls of geometrically decreasing radii (the cheese theorem), put a neutral, rotation-averaged ground state in each, and use Newton's theorem so that distinct neutral spherically symmetric blocks do not interact on average. The Dirichlet condition makes the energy of the large ball at most the sum of the block energies, up to the contribution of the part left unfilled. This approximate subadditivity, with packing errors that tend to zero, gives convergence of the energy per volume along a standard family of radii (the raw sequence need not be monotone); comparison extends the limit to all sequences, and convexity follows by filling a ball with blocks at two different densities. Missing prerequisites: Dirichlet many-body operators on bounded domains, Newton's theorem for spherically symmetric charges, the cheese packing lemma, and rotation averaging of states.

## Sources

- Elliott H. Lieb and Joel L. Lebowitz, *The constitution of matter: Existence of thermodynamics for systems composed of electrons and nuclei*, Advances in Mathematics 9 (1972), no. 3, 316–398. <https://doi.org/10.1016/0001-8708(72)90023-0>
- Elliott H. Lieb and Robert Seiringer, *The Stability of Matter in Quantum Mechanics*, Cambridge University Press, 2009, Chapter 14 (The Thermodynamic Limit for Coulomb Systems, pp. 247–275). <https://doi.org/10.1017/cbo9780511819681>
