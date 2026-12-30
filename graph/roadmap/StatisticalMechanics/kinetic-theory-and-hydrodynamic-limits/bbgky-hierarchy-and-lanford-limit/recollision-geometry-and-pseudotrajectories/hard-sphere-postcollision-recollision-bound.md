# Bad-set bound after a hard-sphere collision

For $w\in B_R$, $y\in\mathbb R^d$, and $\rho>0$, let

$$
K(w,y,\rho)=\{u\in\mathbb R^d:\operatorname{dist}(u,w+\mathbb R y)\le\rho\}
$$

be the cylinder with origin $w$, axis $y$, and radius $\rho$. Fix $v_1\in B_R$ and define, for a post-collisional pair $(\nu,v_2)$ with $(v_2-v_1)\cdot\nu>0$,

$$
v_1^*=v_1-\nu\cdot(v_1-v_2)\nu,
\qquad
v_2^*=v_2+\nu\cdot(v_1-v_2)\nu.
$$

If $\rho\ll R$, then

$$
\left|\left\{(\nu,v_2)\in\mathbb S^{d-1}\times B_R:
(v_2-v_1)\cdot\nu>0,
 v_1^*\in K(w,y,\rho)\text{ or }v_2^*\in K(w,y,\rho)
\right\}\right|
\le C_dR\rho^{d-1}.
$$

Thus hard-sphere scattering carries a cylindrical free-transport recollision obstruction to a comparably small set of impact directions and adjoined velocities.

## Depends on

- [Cylinder bounds for free-transport recollisions](free-transport-recollision-cylinder-bound.md): cylinder $K(w,y,\rho)$
- [Hard-sphere phase space, collision law and pathological trajectories](hard-sphere-phase-space-and-collision-dynamics.md): hard-sphere scattering map

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Lemma 12.2.2; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
