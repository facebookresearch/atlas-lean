# Small recollision bad set for adjoining a hard-sphere particle

Write $\eta_1\ll\eta_2$ when $\eta_1\le C\eta_2$ for a fixed parameter-independent constant, and assume $a,\varepsilon_0,\eta\ll1$ with $a\ll\varepsilon_0\ll\eta\delta$. For every reference configuration $\bar Z_k=(\bar X_k,\bar V_k)\in\mathcal G_k(\varepsilon_0)$ and every attaching label $m\in\{1,\ldots,k\}$, there is a bad set $\mathcal B_k^m(\bar Z_k)\subset\mathbb S^{d-1}\times B_R$ such that

$$
|\mathcal B_k^m(\bar Z_k)|\le Ck\left[
R\eta^{d-1}+R^d\left(\frac a{\varepsilon_0}\right)^{d-1}
+R\left(\frac{\varepsilon_0}{\delta}\right)^{d-1}
\right].
$$

For every sufficiently small $\varepsilon>0$, take any nearby configuration $Z_k=(X_k,\bar V_k)$ with the same velocities as $\bar Z_k$ and $|X_k-\bar X_k|\le a$. For $(\nu,v)\notin\mathcal B_k^m(\bar Z_k)$, attach the new particle at $x_m+\varepsilon\nu$. In the pre-collisional case $\nu\cdot(v-\bar v_m)<0$, the backward free transports of the enlarged positions, with velocities $(\bar V_k,v)$, remain pairwise separated by at least $\varepsilon$ for every $\tau\ge0$. In the post-collisional case $\nu\cdot(v-\bar v_m)>0$, the same separation holds after replacing the attached pair by its scattered pre-collisional positions and velocities. After backward time $\delta$, the resulting enlarged configuration belongs to $\mathcal G_{k+1}(\varepsilon_0/2)$.

## Depends on

- [Good configurations for backward hard-sphere transport](good-hard-sphere-configurations.md): $\mathcal G_k(\varepsilon_0)$
- [Hard-sphere phase space, collision law and pathological trajectories](hard-sphere-phase-space-and-collision-dynamics.md): hard-sphere scattering

## Proof depends on

- [Cylinder bounds for free-transport recollisions](free-transport-recollision-cylinder-bound.md): pre-collisional obstruction
- [Bad-set bound after a hard-sphere collision](hard-sphere-postcollision-recollision-bound.md): post-collisional obstruction

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Notation 12.1.2, Proposition 12.1.1, and Remark 12.1.3, hard-sphere case; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
