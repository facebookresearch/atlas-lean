# Lanford's tensorized hard-sphere Boltzmann–Grad limit

Let $d\ge2$ and let $f_0\ge0$ be a continuous probability density on $\mathbb R_x^d\times\mathbb R_v^d$ satisfying $\|f_0e^{\beta_0|v|^2/2}\|_\infty<\infty$ for some $\beta_0>0$. Under $N\varepsilon^{d-1}=1$, set

$$
\mathcal Z_N=\int_{\mathcal D_N^\varepsilon}\prod_{i=1}^N f_0(x_i,v_i)\,dZ_N
$$

and initialize the $N$ hard spheres with the conditioned product

$$
f_{0,N}(Z_N)=\mathcal Z_N^{-1}\mathbf1_{\mathcal D_N^\varepsilon}(Z_N)
\prod_{i=1}^N f_0(x_i,v_i).
$$

There are $T>0$ and a solution $f(t)$ of the hard-sphere Boltzmann equation with initial data $f_0$ such that, for every fixed $s\ge1$, the Liouville marginals converge uniformly on $[0,T]$ in the sense of observables to the tensorized limit $f(t)^{\otimes s}$. If $f_0$ is Lipschitz, this convergence has rate $O(\varepsilon^\alpha)$ for every $\alpha<(d-1)/(d+1)$.

## Depends on

- [Hard-sphere N-particle flow and s-particle marginals](hard-sphere-dynamics-and-marginals.md): Liouville marginals
- [Boltzmann–Grad scaling limit and propagation of chaos](boltzmann-grad-scaling-and-molecular-chaos.md): scaling and hard-sphere Boltzmann equation
- [Observable convergence outside collision diagonals](observable-convergence-outside-collision-diagonals.md): convergence notion

## Proof depends on

- [Conditioned products give admissible Boltzmann data](conditioned-products-give-admissible-boltzmann-data.md): admissible chaotic initial marginals
- [Convergence of the hard-sphere BBGKY hierarchy to the Boltzmann hierarchy](hard-sphere-bbgky-to-boltzmann-hierarchy-convergence.md): hierarchy convergence and the Lipschitz rate
- [Short-time tensorization of the hard-sphere Boltzmann hierarchy](short-time-tensorization-of-hard-sphere-boltzmann-hierarchy.md): identification of the hierarchy limit

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Theorem 4 and Theorem 8, [doi:10.4171/129](https://doi.org/10.4171/129); original chapter numbering in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
- R. Denlinger, "The propagation of chaos for a rarefied gas of hard spheres in the whole space", *Archive for Rational Mechanics and Analysis* 229 (2018), 885–952, Theorem 12.1(iii), [doi:10.1007/s00205-018-1229-1](https://doi.org/10.1007/s00205-018-1229-1); numbering as in arXiv:1605.00589v4, <https://arxiv.org/abs/1605.00589v4>.
