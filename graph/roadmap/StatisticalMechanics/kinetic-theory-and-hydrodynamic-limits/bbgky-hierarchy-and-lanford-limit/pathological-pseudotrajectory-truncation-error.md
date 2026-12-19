# Error from deleting pathological collision pseudo-trajectories

Fix collision order at most $n$, energy cutoff $R^2$, time separation $\delta$, and $a,\varepsilon_0,\eta\ll1$ with $a\ll\varepsilon_0\ll\eta\delta$. On the separated initial set $\Delta_s(\varepsilon_0)$, delete at every adjunction the bad impact-direction/velocity set that can create a recollision. For the Boltzmann observables,

$$
\left|\sum_{k=0}^n\sum_{J,M}\mathbf1_{\Delta_s(\varepsilon_0)}
\bigl(I_{s,k}^{0,R,\delta}-J_{s,k}^{0,R,\delta}\bigr)\right|
\le Cn^2(s+n)\mathcal E\,\|F_0\|_{0,\beta_0,\mu_0}\|\varphi_s\|_\infty,
$$

where

$$
\mathcal E=R\eta^{d-1}+R^d\left(\frac a{\varepsilon_0}\right)^{d-1}
+R\left(\frac{\varepsilon_0}{\delta}\right)^{d-1}.
$$

For all sufficiently small $\varepsilon$, the BBGKY observables obey the same estimate with $I_{s,k}^{R,\delta}-J_{s,k}^{R,\delta}$ and $\|F_{N,0}\|_{\varepsilon,\beta_0,\mu_0}$. Thus the pathological part vanishes when the truncation parameters are sent to zero in the prescribed order.

## Depends on

- [Energy and collision-time truncation of hierarchy observables](hard-sphere-hierarchy-energy-and-time-truncation.md): bounded collision trees
- [Good configurations for backward hard-sphere transport](recollision-geometry-and-pseudotrajectories/good-hard-sphere-configurations.md): $\Delta_s(\varepsilon_0)$
- [Truncated hard-sphere collision pseudo-trajectories](recollision-geometry-and-pseudotrajectories/truncated-hard-sphere-collision-pseudotrajectories.md): $I$ and $J$ observables
- [Small recollision bad set for adjoining a hard-sphere particle](recollision-geometry-and-pseudotrajectories/recollision-bad-set-for-good-hard-sphere-configurations.md): bad set at each adjunction

## Proof depends on

- [Maxwellian bounds for hard-sphere hierarchy collision operators](hard-sphere-hierarchy-collision-operator-bounds.md): integral error bounds

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Propositions 13.2.1 and 13.3.1, hard-sphere cases; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
