# Rigorous Korteweg–de Vries justification for free-boundary water waves

Solutions of the full two-dimensional irrotational gravity water-wave problem with small long-wave initial data in the Boussinesq–KdV scaling exist on the full $O(\varepsilon^{-1})$ asymptotic timescale and stay $O(\varepsilon)$-close in Sobolev norm to decoupled right- and left-propagating KdV solutions.

**Theorem (Craig; Schneider–Wayne; Lannes).** Consider the one-dimensional ($d = 1$) dimensionless Zakharov–Craig–Sulem pure-gravity water-wave system over flat bottom $y = -1$ with $\varepsilon = \mu \in (0, \varepsilon_0]$. Fix an integer $m \ge 1$ and $T_0 > 0$, and let $A_+(\xi, \tau)$ and $A_-(\xi, \tau)$ be smooth localized solutions on $[0, T_0]$ (belonging to $C([0, T_0]; H^s(\mathbb{R}))$ for $s = s(m)$ sufficiently large) of the right- and left-going Korteweg–de Vries equations

$$
\partial_\tau A_\pm \pm \frac{3}{2} A_\pm \partial_\xi A_\pm \pm \frac{1}{6} \partial_\xi^3 A_\pm = 0.
$$

There exist constants $\varepsilon_0 > 0$ and $C > 0$ such that whenever the initial water-wave data $(\eta_0, \partial_x \psi_0)$ match the counter-propagating KdV profile $(A_+ + A_-, A_+ - A_-)$ at $t = 0$ up to $O(\varepsilon)$ in $H^s(\mathbb{R})$, the unique solution $(\eta^\varepsilon, \psi^\varepsilon)$ of the full free-boundary water-wave system exists on the entire long timescale $[0, T_0 / \varepsilon]$ and satisfies

$$
\sup_{t \in [0, T_0 / \varepsilon]} \left\| \eta^\varepsilon(\cdot, t) - \left( A_+(\cdot - t, \varepsilon t) + A_-(\cdot + t, \varepsilon t) \right) \right\|_{H^m(\mathbb{R})} \le C \varepsilon.
$$

## Depends on

- [Korteweg–de Vries unidirectional shallow-water reduction and solitary waves](korteweg-de-vries-unidirectional-water-wave-reduction.md)
- [Alazard–Burq–Zuily paradifferential local well-posedness for gravity water waves](../hamiltonian-and-well-posedness/alazard-burq-zuily-paradifferential-local-well-posedness.md)

## Proof depends on

- [Korteweg–de Vries unidirectional shallow-water reduction and solitary waves](korteweg-de-vries-unidirectional-water-wave-reduction.md)
- [Alazard–Burq–Zuily paradifferential local well-posedness for gravity water waves](../hamiltonian-and-well-posedness/alazard-burq-zuily-paradifferential-local-well-posedness.md)

## Expansion

A complete expansion splits this justification theorem into: (1) uniform-in-$\varepsilon$ existence on $[0, T_0/\varepsilon]$ of the full water-wave problem in Boussinesq scaling (requiring uniform energy bounds for the rescaled Dirichlet–Neumann operator $G_\mu(\varepsilon\eta)$); (2) consistency error bounds for the counter-propagating KdV ansatz plus explicit $O(\varepsilon)$ bilinear interaction correctors; and (3) stability energy estimates for the error system over $O(\varepsilon^{-1})$ times via Gronwall closure.

## Sources

- W. Craig, *An existence theory for water waves and the Boussinesq and Korteweg–de Vries scaling limits*, Commun. Partial Differ. Equ. 10(8) (1985), 787–1003, [DOI:10.1080/03605308508820396](https://doi.org/10.1080/03605308508820396).
- G. Schneider and C. E. Wayne, *The long-wave limit for the water wave problem I. The case of zero surface tension*, Commun. Pure Appl. Math. 53(12) (2000), 1475–1535, Theorem 1.1, [DOI:10.1002/1097-0312(200012)53:12<1475::aid-cpa1>3.0.co;2-v](https://doi.org/10.1002/1097-0312(200012)53:12%3C1475::aid-cpa1%3E3.0.co;2-v).
- D. Lannes, *The Water Waves Problem: Mathematical Analysis and Asymptotics*, AMS (2013), Chapter 7, Section 7.2, [DOI:10.1090/surv/188](https://doi.org/10.1090/surv/188).
