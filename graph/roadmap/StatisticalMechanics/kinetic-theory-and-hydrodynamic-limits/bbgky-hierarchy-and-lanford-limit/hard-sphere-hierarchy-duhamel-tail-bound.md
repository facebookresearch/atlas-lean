# Geometric tail bound for hierarchy Duhamel series

Fix $\beta_0>0$, $\mu_0\in\mathbb R$, $s\ge1$, and $t\in[0,T]$, where $T$ is the common short existence time. Let $I_s(t)$ and $I_s^0(t)$ be the BBGKY and Boltzmann observables, and $I_{s,k}(t)$ and $I_{s,k}^0(t)$ their $k$-collision Duhamel terms. There is $C>0$, independent of $N$, such that for every $n\ge1$,

$$
\left\|I_s(t)-\sum_{k=0}^n I_{s,k}(t)\right\|_\infty
\le C\|\varphi_s\|_\infty 2^{-n}\|F_{N,0}\|_{\varepsilon,\beta_0,\mu_0},
$$

and

$$
\left\|I_s^0(t)-\sum_{k=0}^n I_{s,k}^0(t)\right\|_\infty
\le C\|\varphi_s\|_\infty 2^{-n}\|F_0\|_{0,\beta_0,\mu_0}.
$$

Thus convergence of the hierarchy observables reduces uniformly to finitely many collision trees.

## Depends on

- [Collision-tree observables for the BBGKY and Boltzmann hierarchies](hierarchy-collision-tree-observables.md): $I_s$, $I_s^0$, and their collision-order terms
- [Short-time solutions of the filtered BBGKY and Boltzmann hierarchies](short-time-bbgky-and-boltzmann-hierarchy-solutions.md): common short interval

## Proof depends on

- [Maxwellian bounds for hard-sphere hierarchy collision operators](hard-sphere-hierarchy-collision-operator-bounds.md): geometric contraction

## Sources

- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Proposition 7.1.1; numbering as in arXiv:1208.5753v2, <https://arxiv.org/abs/1208.5753v2>.
