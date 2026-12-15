# Lanford's hard-sphere Boltzmann–Grad limit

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

- Gallagher–Saint-Raymond–Texier, Theorem 4, says that the distribution function "converges to the solution to the Boltzmann equation" in the sense of observables for continuous probability data with a Maxwellian bound and hard-sphere data initially distributed according to $f_0$ and "independent".
- Immediately after Theorem 8, the book says that "[s]olutions to the Boltzmann hierarchy issued from tensorized initial data are themselves tensorized" and therefore reduce to the nonlinear Boltzmann equation.
- In Denlinger's scaling $N\varepsilon^{d-1}=\ell^{-1}$, so $\ell=1$ under the normalization on this page. Theorem 12.1(iii) assumes the bounds (205)–(206), nonuniformly $f_0$-chaotic BBGKY data for a Lipschitz probability density $f_0$, the Boltzmann-hierarchy initial data $f_\infty^{(s)}(0)=f_0^{\otimes s}$, and $t\in[0,T_L]$ with $T_L<C_d\ell e^{\mu_0}\beta_0^{(d+1)/2}$; it then states that his hierarchy solution $f_\infty^{(s)}(t)$, which is $f^{(s)}(t)$ above, equals $f_t^{\otimes s}$, where $f_t$ solves the Boltzmann equation. Its proof takes tensorization from §10's opening paragraph, which combines the hierarchy uniqueness of Theorem 10.1 with the "well-known" existence of a unique smooth solution for smooth $f_0$ [6, 8]. The book likewise does not supply the required nonlinear existence result in the hypotheses above, so the settled statement on this page stops at hierarchy convergence.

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
