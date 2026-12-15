# Admissible Boltzmann hierarchy data

Let

$$
\Omega_s=\{Z_s\in\mathbb R^{2ds}:x_i\ne x_j\text{ for }i\ne j\}.
$$

A family $F_0=(f_0^{(s)})_{s\ge1}$ is *admissible Boltzmann data* when every $f_0^{(s)}$ is nonnegative, integrable, and continuous on $\Omega_s$; the family is consistent,

$$
\int_{\mathbb R^{2d}}f_0^{(s+1)}(Z_s,z_{s+1})\,dz_{s+1}=f_0^{(s)}(Z_s);
$$

and there are $\beta_0>0$ and $\mu_0\in\mathbb R$ and hard-sphere BBGKY initial data $F_{0,N}\in\mathbf X_{\varepsilon,\beta_0,\mu_0}$, uniformly bounded under $N\varepsilon^{d-1}=1$, such that for every fixed $s$,

$$
f_{0,N}^{(s)}\longrightarrow f_0^{(s)}
$$

locally uniformly on $\Omega_s$.

## Depends on

- [Maxwellian-weighted spaces for particle hierarchies](maxwellian-weighted-hierarchy-spaces.md): uniform hierarchy bound
- [Hard-sphere N-particle flow and s-particle marginals](hard-sphere-dynamics-and-marginals.md): microscopic marginals
- [Boltzmann–Grad scaling limit and propagation of chaos](boltzmann-grad-scaling-and-molecular-chaos.md): scaling

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Definition 6.1.1; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
