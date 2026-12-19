# Generalized gradient corrector in stationary ergodic random media

Even when no stationary periodic corrector $\chi(\omega)$ exists in $L^2(\mathbb{P})$, the abstract Weyl decomposition yields a unique curl-free mean-zero stationary gradient field $\Phi_e \in L^2_{\mathrm{pot}}(\mathbb{P})$ solving the homogenized corrector equation.

Let $(\Omega, \mathcal{F}, \mathbb{P}, (\tau_x)_{x \in \mathbb{R}^d})$ be a stationary ergodic uniformly elliptic random diffusion medium with symmetric conductivity matrix $a(\omega)$ satisfying $\lambda I_d \le a(\omega) \le \Lambda I_d$ ($0 < \lambda \le \Lambda < \infty$) and horizontal gradient $D = (D_1, \dots, D_d)$ on $L^2(\mathbb{P})$. Let $L^2_{\mathrm{pot}}(\mathbb{P}) \subset L^2(\mathbb{P}, \mathbb{R}^d)$ be the $L^2$-closure of gradients $\{D F : F \in H^1(\mathbb{P})\}$, and let $L^2_{\mathrm{sol}}(\mathbb{P}) := L^2_{\mathrm{pot}}(\mathbb{P})^\perp$ be the orthogonal subspace of weakly divergence-free (solenoidal) random vector fields.

**Theorem (Papanicolaou–Varadhan–Kozlov corrector existence).** For each direction $e \in \mathbb{R}^d$, by the Lax–Milgram / Hilbert projection theorem on $L^2_{\mathrm{pot}}(\mathbb{P})$, there exists a unique stationary potential field $\Phi_e \in L^2_{\mathrm{pot}}(\mathbb{P})$ such that:

1. $\mathbb{E}[\Phi_e] = 0$ and $\Phi_e$ is curl-free in the distributional sense ($D_i \Phi_{e,j} = D_j \Phi_{e,i}$);
2. the flux $a(e + \Phi_e)$ belongs to $L^2_{\mathrm{sol}}(\mathbb{P})$, meaning

$$
\mathbb{E}\bigl[\langle a(\omega)(e + \Phi_e(\omega)), \Psi(\omega) \rangle\bigr] = 0 \qquad \text{for every } \Psi \in L^2_{\mathrm{pot}}(\mathbb{P});
$$

3. $\Phi_e$ is the unique minimizer of the homogenized Dirichlet energy

$$
e^\top D_{\mathrm{eff}} e := \inf_{\Psi \in L^2_{\mathrm{pot}}(\mathbb{P})} \mathbb{E}\bigl[(e + \Psi(\omega))^\top a(\omega) (e + \Psi(\omega))\bigr] = \mathbb{E}\bigl[(e + \Phi_e)^\top a (e + \Phi_e)\bigr],
$$

and the symmetric effective diffusivity matrix $D_{\mathrm{eff}}$ satisfies the Voigt–Reuss bounds $\lambda I_d \le \bigl(\mathbb{E}[a^{-1}]\bigr)^{-1} \le D_{\mathrm{eff}} \le \mathbb{E}[a] \le \Lambda I_d$.

## Depends on

- [Stationary ergodic random medium and environment-viewed-from-the-particle process](stationary-ergodic-random-medium-and-environment-process.md)
- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md)

## Proof depends on

- [Stationary ergodic random medium and environment-viewed-from-the-particle process](stationary-ergodic-random-medium-and-environment-process.md)
- [Existence and uniqueness of weak solutions of the abstract Poisson problem](../../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md)

## Sources

- S. M. Kozlov, *Averaging of random operators*, Math. USSR Sb. 37 (1980), 167–180, Section 2, [IOPscience](https://doi.org/10.1070/SM1980v037n02ABEH001948).
- T. Komorowski, C. Landim, and S. Olla, *Fluctuations in Markov Processes: Time Symmetry and Martingale Approximation*, Grundlehren der mathematischen Wissenschaften 345, Springer (2012), Chapter 9, Section 9.6, [Springer](https://doi.org/10.1007/978-3-642-29880-6).
