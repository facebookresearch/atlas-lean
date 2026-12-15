# Lanford hierarchy convergence for conditioned hard-sphere data

Let $d\ge2$ and let $f_0\ge0$ be a continuous probability density on $\mathbb R_x^d\times\mathbb R_v^d$ satisfying $\|f_0e^{\beta_0|v|^2/2}\|_\infty<\infty$ for some $\beta_0>0$. Choose $\mu_0\in\mathbb R$ so that $e^{\mu_0}\|f_0e^{\beta_0|v|^2/2}\|_\infty\le1$. Under $N\varepsilon^{d-1}=1$, set

$$
\mathcal Z_N=\int_{\mathcal D_N^\varepsilon}\prod_{i=1}^N f_0(x_i,v_i)\,dZ_N
$$

and initialize the $N$ hard spheres with

$$
f_{0,N}(Z_N)=\mathcal Z_N^{-1}\mathbf1_{\mathcal D_N^\varepsilon}(Z_N)
\prod_{i=1}^N f_0(x_i,v_i).
$$

There is $T>0$ such that the Liouville marginals converge, uniformly on $[0,T]$ in the sense of observables, to the unique mild solution $F=(f^{(s)})_{s\ge1}$ in the class of revised Theorem 7 for the hard-sphere Boltzmann hierarchy with initial data $(f_0^{\otimes s})_{s\ge1}$.

## Remarks

The sources' claims beyond the statement above.

- Gallagher–Saint-Raymond–Texier, Theorem 4, states: “Consider the system of $N$ hard spheres of diameter $\varepsilon$, initially distributed according to $f_0$ and “independent”, governed by the system (1.0.1)-(1.0.2). Then, in the Boltzmann-Grad limit $N\to\infty$, $N\varepsilon^{d-1}=1$, its distribution function converges to the solution to the Boltzmann equation (2.1.1) with the cross-section $b(w,\omega):=(\omega\cdot w)_+$ and with initial data $f_0$, in the sense of observables.”
- Immediately after Theorem 8, Gallagher–Saint-Raymond–Texier state: “Solutions to the Boltzmann hierarchy issued from tensorized initial data are themselves tensorized.”
- Denlinger, Theorem 12.1(iii), states: “if $f_\infty^{(s)}(0)=f_0^{\otimes s}$ $\forall s\in\mathbb N$ for some Lipschitz-continuous probability density $f_0(x,v)$, and likewise $\{\{f_N^{(s)}(0)\}_{1\le s\le N}\}_{N\in\mathbb N}$ is nonuniformly $f_0$-chaotic (see Section 2), then $f_\infty^{(s)}(t)=f_t^{\otimes s}$ $\forall s\in\mathbb N$ for $t\in[0,T_L]$ where $f_t$ solves Boltzmann’s equation, and $\{\{f_N^{(s)}(t)\}_{1\le s\le N}\}_{N\in\mathbb N}$ is nonuniformly $f_t$-chaotic for $t\in[0,T_L]$.”

## Depends on

- [Hard-sphere N-particle flow and s-particle marginals](hard-sphere-dynamics-and-marginals.md): Liouville marginals
- [Boltzmann–Grad scaling limit and propagation of chaos](boltzmann-grad-scaling-and-molecular-chaos.md): scaling
- [Hard-sphere Boltzmann hierarchy](hard-sphere-boltzmann-hierarchy.md): limiting hierarchy
- [Short-time solutions of the filtered BBGKY and Boltzmann hierarchies](short-time-bbgky-and-boltzmann-hierarchy-solutions.md): unique hierarchy solution class
- [Observable convergence outside collision diagonals](observable-convergence-outside-collision-diagonals.md): convergence notion

## Proof depends on

- [Conditioned products give admissible Boltzmann data](conditioned-products-give-admissible-boltzmann-data.md): admissible chaotic initial marginals
- [Convergence of the hard-sphere BBGKY hierarchy to the Boltzmann hierarchy](hard-sphere-bbgky-to-boltzmann-hierarchy-convergence.md): hierarchy convergence

## Sources

- O. E. Lanford III, "Time evolution of large classical systems", in *Dynamical Systems, Theory and Applications*, Lecture Notes in Physics 38, Springer, 1975, pp. 1–111, [doi:10.1007/3-540-07171-7_1](https://doi.org/10.1007/3-540-07171-7_1).
- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Theorem 4, Proposition 6.1.2, and Theorem 8, [doi:10.4171/129](https://doi.org/10.4171/129); original chapter numbering in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
- I. Gallagher, L. Saint-Raymond, and B. Texier, official revised Chapter 5, Theorem 7, <https://ems.press/content/book-files/23154>.
- R. Denlinger, "The propagation of chaos for a rarefied gas of hard spheres in the whole space", *Archive for Rational Mechanics and Analysis* 229 (2018), 885–952, Theorem 12.1 and its proof, [doi:10.1007/s00205-018-1229-1](https://doi.org/10.1007/s00205-018-1229-1); numbering as in arXiv:1605.00589v4, <https://arxiv.org/abs/1605.00589v4>.
- C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer, 1994, Chapter 4, [doi:10.1007/978-1-4419-8524-8](https://doi.org/10.1007/978-1-4419-8524-8).
