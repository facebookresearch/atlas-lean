# Caffarelli's interior and boundary regularity for optimal transport maps

When $\mu = f\, \mathcal{L}^d|_{\Omega_0}$ and $\nu = g\, \mathcal{L}^d|_{\Omega_1}$ have Hölder-continuous densities bounded above and below on bounded domains with convex target $\Omega_1$, Brenier's potential $\psi$ belongs to $C^{2,\alpha}_{\mathrm{loc}}(\Omega_0)$, and extends to $C^{2,\alpha}(\overline{\Omega_0})$ when both domains are $C^2$ and uniformly convex.

**Theorem (Caffarelli, 1990–1996).** Let $\Omega_0, \Omega_1 \subset \mathbb{R}^d$ ($d \ge 2$) be nonempty bounded open sets, let $f \in L^1_+(\Omega_0)$ and $g \in L^1_+(\Omega_1)$ satisfy $0 < \lambda \le f, g \le \Lambda < \infty$ with $\int_{\Omega_0} f = \int_{\Omega_1} g = 1$, and let $\psi$ be the convex Brenier potential pushing $f\, dx|_{\Omega_0}$ to $g\, dy|_{\Omega_1}$.

1. **Interior regularity (Caffarelli, 1990, 1992 JAMS):** Assume $\Omega_1$ is **convex**. Then $\psi$ is an Aleksandrov solution of the Monge–Ampère equation in $\Omega_0$, is strictly convex in $\Omega_0$, and satisfies $\psi \in C^{1, \beta}_{\mathrm{loc}}(\Omega_0)$ for some $\beta \in (0, 1)$. If in addition $f \in C^{0, \alpha}(\Omega_0)$ and $g \in C^{0, \alpha}(\Omega_1)$ ($\alpha \in (0, 1)$), then $\psi \in C^{2, \alpha}_{\mathrm{loc}}(\Omega_0)$ and $T = \nabla\psi$ is a $C^{1, \alpha}_{\mathrm{loc}}$ diffeomorphism onto its image.
2. **Global boundary regularity (Caffarelli, 1992 CPAM, 1996 Ann. Math.):** If $\Omega_0$ and $\Omega_1$ are both $C^2$ and uniformly convex, then $\psi \in C^{1, \beta}(\overline{\Omega_0})$ for bounded densities; if in addition $f \in C^{0, \alpha}(\overline{\Omega_0})$ and $g \in C^{0, \alpha}(\overline{\Omega_1})$, then $\psi \in C^{2, \alpha}(\overline{\Omega_0})$ and $\nabla\psi : \overline{\Omega_0} \to \overline{\Omega_1}$ is a global $C^{1, \alpha}$ diffeomorphism.

## Expansion

Break Caffarelli's regularity theory into four modular components: (1) convexity of $\Omega_1$ implies Brenier solutions are Aleksandrov solutions (Caffarelli 1992 JAMS); (2) Caffarelli's localization theorem excluding exposed extremal line segments in contact sets, yielding strict convexity and $C^{1,\beta}_{\mathrm{loc}}$ regularity; (3) affine-invariant perturbation and Schauder $C^{2,\alpha}_{\mathrm{loc}}$ estimates for $\det D^2 \psi = f / (g \circ \nabla\psi)$; and (4) oblique-derivative boundary barriers on uniformly convex $C^2$ domains yielding global $C^{1,\beta}$ (1992 CPAM) and $C^{2,\alpha}$ (1996 Ann. Math.) regularity.

## Depends on

- [Monge–Ampère equation for Brenier's convex potential](monge-ampere-equation-for-brenier-potential.md)

## Proof depends on

- [Monge–Ampère equation for Brenier's convex potential](monge-ampere-equation-for-brenier-potential.md)
- [Brenier's theorem](../brenier-s-theorem/brenier.md)

## Sources

- L. A. Caffarelli, [*A localization property of viscosity solutions to the Monge–Ampère equation and their strict convexity*](https://doi.org/10.2307/1971509), Ann. of Math. 131(1) (1990), 129–134.
- L. A. Caffarelli, [*The regularity of mappings with a convex potential*](https://doi.org/10.1090/S0894-0347-1992-1124980-8), J. Amer. Math. Soc. 5(1) (1992), 99–104.
- L. A. Caffarelli, [*Boundary regularity of maps with convex potentials*](https://doi.org/10.1002/cpa.3160450905), Comm. Pure Appl. Math. 45(9) (1992), 1141–1151.
- L. A. Caffarelli, [*Boundary regularity of maps with convex potentials—II*](https://doi.org/10.2307/2118564), Ann. of Math. 144(3) (1996), 453–496.
- A. Figalli, [*The Monge–Ampère Equation and Its Applications*](https://doi.org/10.4171/170), EMS, 2017: Chapter 4, Theorems 4.10 and 4.14.
