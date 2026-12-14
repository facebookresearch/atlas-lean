# Lanford's theorem on the hard-sphere Boltzmann–Grad limit

For chaotic hard-sphere initial data with uniform Maxwellian bounds in the Boltzmann–Grad limit $N \varepsilon^{d-1} = 1$, Lanford proved that for an explicit short time $T^* > 0$, every $s$-particle marginal converges to $f(t)^{\otimes s}$ solving the Boltzmann equation.

Let $d \ge 2$ ($d = 3$ in the classical hard-sphere gas), and consider $N$ hard spheres of diameter $\varepsilon > 0$ in $\mathbb{R}^d$ (or $\mathbb{T}^d$) under the Boltzmann–Grad scaling $N \varepsilon^{d-1} = 1$ as $N \to \infty$. Let $f_0 : \mathbb{R}^d \times \mathbb{R}^d \to [0, \infty)$ be a continuous probability density satisfying the Maxwellian bound

$$
0 \le f_0(x, v) \le e^{-\mu_0 - \frac{\beta_0}{2} |v|^2}
\qquad \text{for all } (x, v) \in \mathbb{R}^d \times \mathbb{R}^d,
$$

for constants $\beta_0 > 0$ and $\mu_0 \in \mathbb{R}$. Let the initial $N$-particle density $f_{0,N}$ be the conditioned product measure (a prototypical $f_0$-chaotic initial datum)

$$
f_{0,N}(Z_N) = \frac{1}{\mathcal{Z}_N}\, \mathbf{1}_{\mathcal{D}_N^\varepsilon}(Z_N) \prod_{i=1}^{N} f_0(x_i, v_i).
$$

**Theorem (Lanford, 1975; Gallagher–Saint-Raymond–Texier, 2013).** There exists an explicit positive time $T^* = T^*(\beta_0, \mu_0) > 0$ (for large $\beta_0$ of the order of $e^{\mu_0} \beta_0^{d/2}$; Gallagher–Saint-Raymond–Texier, Remark 5.1.5) such that:

1. The inhomogeneous hard-sphere Boltzmann equation $\partial_t f + v \cdot \nabla_x f = Q_{\mathrm{HS}}(f, f)$, with the hard-sphere collision operator $Q_{\mathrm{HS}}$ of [the Boltzmann–Grad page](boltzmann-grad-scaling-and-molecular-chaos.md), with initial datum $f_0$ has a unique mild solution $f$ on $[0, T^*]$ in the Maxwellian-weighted $L^\infty$ space.
2. In the Boltzmann–Grad limit $N \to \infty$, $N \varepsilon^{d-1} = 1$, for every fixed $s \ge 1$ and every $t \in [0, T^*]$, the $s$-particle marginal $f_N^{(s)}(t)$ of the deterministic hard-sphere Liouville flow converges to $f(t)^{\otimes s}$ in the sense of observables (Gallagher–Saint-Raymond–Texier, Definition 6.2.1): for every $\varphi_s \in C_c(\mathbb{R}^{ds})$,

$$
\lim_{\substack{N \to \infty \\ N \varepsilon^{d-1} = 1}} \int \varphi_s(V_s)\, f_N^{(s)}(t, X_s, V_s)\, dV_s = \int \varphi_s(V_s) \prod_{i=1}^{s} f(t, x_i, v_i)\, dV_s,
$$

locally uniformly in $X_s = (x_1, \dots, x_s)$ outside the diagonals $\{x_i = x_j\}$.

Lanford's theorem rigorously resolves the emergence of irreversible Boltzmann dynamics from time-reversible Newtonian hard-sphere collisions on $[0, T^*]$ without assuming molecular chaos at positive times.

## Depends on

- [Boltzmann–Grad scaling limit and propagation of chaos](boltzmann-grad-scaling-and-molecular-chaos.md): Boltzmann–Grad scaling $N\varepsilon^{d-1} = 1$ and $f_0$-chaoticity
- [BBGKY hierarchy for hard-sphere marginals](bbgky-hierarchy-for-hard-spheres.md): BBGKY hierarchy and iterated Dyson series for hard-sphere marginals

## Proof depends on

- [Boltzmann–Grad scaling limit and propagation of chaos](boltzmann-grad-scaling-and-molecular-chaos.md): convergence of conditioned product initial data to $f_0^{\otimes s}$
- [BBGKY hierarchy for hard-sphere marginals](bbgky-hierarchy-for-hard-spheres.md): short-time absolute convergence of the BBGKY and Boltzmann Dyson series

## Expansion

Decompose Lanford's proof into: (1) functional spaces with Maxwellian weights $e^{-\mu - \beta |v|^2 / 2}$ and uniform $L^\infty$ continuity estimates for the BBGKY collision operators $\mathcal{C}_{s,s+1}^\varepsilon$; (2) Cauchy–Kowalevski / contraction bound proving absolute convergence of both the BBGKY and Boltzmann Dyson series on $[0, T^*]$ uniformly in $N$; (3) geometric backward-flow pseudo-trajectory analysis showing that recollision sets have vanishing Lebesgue measure as $\varepsilon \to 0$; (4) term-by-term convergence of the BBGKY series to the Boltzmann hierarchy solution $f(t)^{\otimes s}$.

## Sources

- O. E. Lanford III, "Time evolution of large classical systems", in *Dynamical Systems, Theory and Applications*, Lecture Notes in Physics 38, Springer, 1975, pp. 1–111, [doi:10.1007/3-540-07171-7_1](https://doi.org/10.1007/3-540-07171-7_1).
- I. Gallagher, L. Saint-Raymond, and B. Texier, *From Newton to Boltzmann: Hard Spheres and Short-Range Potentials*, EMS, 2013, Theorem 1 and Chapters 5–6 (Theorem 8, Definition 6.2.1 and Remark 5.1.5 in the numbering of arXiv:1208.5753), [doi:10.4171/129](https://doi.org/10.4171/129).
- C. Cercignani, R. Illner, and M. Pulvirenti, *The Mathematical Theory of Dilute Gases*, Springer, 1994, Chapter 4, [doi:10.1007/978-1-4419-8524-8](https://doi.org/10.1007/978-1-4419-8524-8).
