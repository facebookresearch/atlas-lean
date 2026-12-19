# Proximity of BBGKY and Boltzmann pseudo-trajectories

Fix a collision tree with times in $\mathcal T_{n,\delta}(t)$, bounded velocities, and every impact direction and adjoined velocity outside the corresponding recollision bad set. Start both pseudo-trajectories from the same $Z_s=(X_s,V_s)$ with $X_s\in\Delta_s^X(\varepsilon_0)$ and $V_s\in B_R^s\setminus\mathcal M_s(X_s)$. Let $Z_{s+i}^{\varepsilon}$ be the backward hard-sphere BBGKY pseudo-trajectory and $Z_{s+i}^0$ its point-collision Boltzmann counterpart.

For sufficiently small $\varepsilon$, after the $i$th adjunction and for every $k\le s+i$,

$$
|x_k^\varepsilon(t_{i+1})-x_k^0(t_{i+1})|\le \varepsilon i,
\qquad
v_k^\varepsilon(t_{i+1})=v_k^0(t_{i+1}).
$$

In particular the microscopic pseudo-trajectory has no recollision and remains uniformly close to its Boltzmann counterpart through every fixed finite collision tree.

## Depends on

- [Truncated hard-sphere collision pseudo-trajectories](recollision-geometry-and-pseudotrajectories/truncated-hard-sphere-collision-pseudotrajectories.md): $Z_{s+i}^{\varepsilon}$ and $Z_{s+i}^0$
- [Small recollision bad set for adjoining a hard-sphere particle](recollision-geometry-and-pseudotrajectories/recollision-bad-set-for-good-hard-sphere-configurations.md): stability outside $\mathcal B_k^m$

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Lemma 14.1.1, hard-sphere case; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
