# Energy and collision-time truncation of hierarchy observables

Fix $s\ge1$ and $t\in[0,T]$. Truncate each BBGKY and Boltzmann collision-tree observable after at most $n$ collisions, to total kinetic energy at most $R^2$, and to ordered collision times separated by at least $\delta>0$. There are constants $C,C'>0$, independent of $N,n,R,$ and $\delta$, such that the energy-truncation errors are bounded by

$$
C\|\varphi_s\|_\infty e^{-C'\beta_0R^2}
\|F_{N,0}\|_{\varepsilon,\beta_0,\mu_0}
$$

for BBGKY and by the analogous expression with $F_0$ for Boltzmann. The subsequent time-separation errors are bounded by

$$
C n^2\frac{\delta}{T}\|\varphi_s\|_\infty
\|F_{N,0}\|_{\varepsilon,\beta_0,\mu_0}
$$

and analogously for $F_0$. Together with the Duhamel tail, these estimates reduce convergence to finitely many bounded-energy, time-separated collision pseudo-trajectories.

## Depends on

- [Collision-tree observables for the BBGKY and Boltzmann hierarchies](hierarchy-collision-tree-observables.md): energy and time truncations
- [Geometric tail bound for hierarchy Duhamel series](hard-sphere-hierarchy-duhamel-tail-bound.md): finite collision expansion

## Proof depends on

- [Maxwellian bounds for hard-sphere hierarchy collision operators](hard-sphere-hierarchy-collision-operator-bounds.md): weighted collision estimates

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Propositions 7.2.1 and 7.3.1 and Corollary 7.4.1; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
