# Conditioned products give admissible Boltzmann data

Let $f_0\ge0$ be a continuous probability density with $e^{\mu_0}|f_0|_{0,1,\beta_0}\le1$ for some $\beta_0>0$ and $\mu_0\in\mathbb R$. Under $N\varepsilon^{d-1}=1$, set

$$
\mathcal Z_N=\int_{\mathcal D_N^\varepsilon}f_0^{\otimes N}(Z_N)\,dZ_N
$$

and define the conditioned product

$$
f_{0,N}^{(N)}(Z_N)=\mathcal Z_N^{-1}\mathbf1_{\mathcal D_N^\varepsilon}(Z_N)
f_0^{\otimes N}(Z_N)
$$

and let $F_{0,N}$ be its marginals. For every $\mu_0'<\mu_0$, these marginals are uniformly bounded in $\mathbf X_{\varepsilon,\beta_0,\mu_0'}$ for all sufficiently small $\varepsilon$, and for every fixed $s$,

$$
f_{0,N}^{(s)}\longrightarrow f_0^{\otimes s}
$$

locally uniformly away from the position diagonals. Thus $F_0=(f_0^{\otimes s})_{s\ge1}$ is admissible Boltzmann initial data, with $F_{0,N}$ an associated BBGKY family.

## Depends on

- [Admissible Boltzmann hierarchy data](admissible-boltzmann-hierarchy-data.md): admissibility criterion
- [Hard-sphere N-particle flow and s-particle marginals](hard-sphere-dynamics-and-marginals.md): hard-sphere marginals
- [Boltzmann–Grad scaling limit and propagation of chaos](boltzmann-grad-scaling-and-molecular-chaos.md): scaling and chaotic data
- [Maxwellian-weighted spaces for particle hierarchies](maxwellian-weighted-hierarchy-spaces.md): uniform hierarchy bound

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Proposition 6.1.2 and its proof; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
