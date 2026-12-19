# Termwise convergence of truncated hierarchy observables

Fix $s$, a collision order $k$, $t<T$, and the energy, time-separation, and recollision truncations. In the Boltzmann–Grad scaling $N\varepsilon^{d-1}=1$, the truncated hard-sphere BBGKY collision-tree observable converges locally uniformly outside the position diagonals to the corresponding Boltzmann observable.

The comparison separates into three vanishing errors:

1. replacing associated admissible BBGKY initial data by the limiting Boltzmann data;
2. replacing the microscopic collision prefactor $\frac{(N-s)!}{(N-s-k)!}\varepsilon^{k(d-1)}$ by $1$;
3. replacing the BBGKY pseudo-trajectory by the Boltzmann pseudo-trajectory, whose positions differ by $O(k\varepsilon)$ and whose velocities agree.

For conditioned tensor-product Lipschitz data, the first and third errors are respectively $O(\varepsilon(s+k))$ and $O(\varepsilon k\|\nabla_x f_0\|_\infty)$ after summing the finitely many collision contributions.

## Depends on

- [Admissible Boltzmann hierarchy data](admissible-boltzmann-hierarchy-data.md): associated initial data
- [Observable convergence outside collision diagonals](observable-convergence-outside-collision-diagonals.md): convergence notion
- [Energy and collision-time truncation of hierarchy observables](hard-sphere-hierarchy-energy-and-time-truncation.md): truncated collision trees
- [Truncated hard-sphere collision pseudo-trajectories](recollision-geometry-and-pseudotrajectories/truncated-hard-sphere-collision-pseudotrajectories.md): common nonpathological tree domain

## Proof depends on

- [Conditioned products give admissible Boltzmann data](conditioned-products-give-admissible-boltzmann-data.md): quantitative initial-marginal estimate for the Lipschitz rate
- [Proximity of BBGKY and Boltzmann pseudo-trajectories](bbgky-and-boltzmann-pseudotrajectory-proximity.md): microscopic translation control

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Lemmas 14.2.1–14.2.3; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
