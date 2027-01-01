# Observable convergence outside collision diagonals

Let $h_N^{(s)}\in C^0(\mathcal D_s^\varepsilon;\mathbb R)$ and $h^{(s)}\in C^0(\Omega_s;\mathbb R)$, where

$$
\Omega_s=\{(X_s,V_s):x_i\ne x_j\text{ for }i\ne j\}.
$$

The sequence $(h_N^{(s)})_{1\le s\le N}$ *converges on average and locally uniformly outside the diagonals* to $(h^{(s)})_{s\ge1}$ when, for every fixed $s$ and every $\varphi_s\in C_c^0(\mathbb R^{ds};\mathbb R)$,

$$
\int_{\mathbb R^{ds}}\varphi_s(V_s)
\bigl(h_N^{(s)}-h^{(s)}\bigr)(X_s,V_s)\,dV_s\longrightarrow0
$$

locally uniformly in $X_s$ with pairwise distinct positions.

## Depends on

- [Hard-sphere phase space, collision law and pathological trajectories](recollision-geometry-and-pseudotrajectories/hard-sphere-phase-space-and-collision-dynamics.md): domains $\mathcal D_s^\varepsilon$

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Definition 6.2.1 and Lemma 6.2.2; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
