# Alazard–Burq–Zuily paradifferential local well-posedness for gravity water waves

The $d$-dimensional gravity water-wave Cauchy problem is locally well-posed in low-regularity Sobolev spaces requiring only $H^{s+1/2}$ free surfaces ($s > 1 + d/2$, corresponding to $C^{3/2+\varepsilon}$ surfaces with Lipschitz velocities) under the Rayleigh–Taylor sign condition and bottom separation.

**Theorem (Alazard–Burq–Zuily, Theorem 1.2).** Let $d \ge 1$, $g > 0$, $\sigma = 0$, and $s > 1 + d/2$. Let $O \subseteq \mathbb{R}^d \times \mathbb{R}$ be a connected open fluid container (arbitrary rough bottom $\Gamma = \partial O$, or infinite depth $O = \mathbb{R}^d \times \mathbb{R}$), and suppose initial data $(\eta_0, \psi_0)$ satisfy:

1. $(\eta_0, \psi_0) \in H^{s+1/2}(\mathbb{R}^d) \times H^{s+1/2}(\mathbb{R}^d)$ and $(V_0, B_0) \in H^s(\mathbb{R}^d) \times H^s(\mathbb{R}^d)$;
2. there exists $h > 0$ such that the fluid strip $\{(x, y) : \eta_0(x) - h < y < \eta_0(x)\}$ lies inside $\Omega(0) = \{(x, y) \in O : y < \eta_0(x)\}$;
3. there exists $c > 0$ such that the initial Taylor coefficient satisfies $a_0(x) \ge c$ for all $x \in \mathbb{R}^d$.

Then there exists $T > 0$ such that the Zakharov–Craig–Sulem gravity water-wave Cauchy problem has a unique solution $(\eta, \psi) \in C^0([0, T]; H^{s+1/2}(\mathbb{R}^d) \times H^{s+1/2}(\mathbb{R}^d))$ with $(V, B) \in C^0([0, T]; H^s(\mathbb{R}^d) \times H^s(\mathbb{R}^d))$, satisfying the strip-separation condition with depth $h/2$ and the Taylor sign condition $a(t, x) \ge c/2$ for all $(t, x) \in [0, T] \times \mathbb{R}^d$.

## Depends on

- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Proof depends on

- [Paralinearization of the Dirichlet–Neumann operator and water-wave system](paralinearization-of-dirichlet-neumann-and-water-waves.md)
- [Rayleigh–Taylor sign condition for gravity water waves](rayleigh-taylor-sign-condition-for-gravity-waves.md)

## Expansion

A complete expansion splits this result into: (1) elliptic regularity estimates for the straightened Laplace problem in $H^{s+1/2}$ domains with rough bottom; (2) symbolic paralinearization of $G(\eta)\psi$ and the dynamic equation; (3) symbolic paradifferential symmetrizer construction and a priori $H^s$ energy estimates for $(\partial_t + T_V \cdot \nabla + \mathrm{i} T_\gamma) u = f$; (4) contraction estimates for the difference of two solutions in lower-order spaces (uniqueness); and (5) regularized existence and strong $C^0([0, T]; H^s)$ continuity via Bona–Smith approximation.

## Sources

- T. Alazard, N. Burq, and C. Zuily, *On the Cauchy problem for gravity water waves*, Invent. Math. 198(1) (2014), 71–163, Theorem 1.2, [DOI:10.1007/s00222-014-0498-z](https://doi.org/10.1007/s00222-014-0498-z).
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 4, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
