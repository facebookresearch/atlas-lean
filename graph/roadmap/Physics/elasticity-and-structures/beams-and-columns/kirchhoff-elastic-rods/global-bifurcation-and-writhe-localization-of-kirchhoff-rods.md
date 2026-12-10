# Global bifurcation, localized writhing, and plectoneme formation in Kirchhoff rods

Beyond the linear buckling threshold, twisted elastic rods exhibit global Rabinowitz bifurcation continua, exact hyperbolic-secant homoclinic loop equilibria under tension, and topological conservation of linking number $\mathrm{Lk} = \mathrm{Tw} + \mathrm{Wr}$ in closed framed rings.

**Theorem (Global rod bifurcation and twist–writhe localization).** For a naturally straight isotropic Kirchhoff rod of bending stiffness $B > 0$ and torsional stiffness $C > 0$:

**1. (Global bifurcation branches.)** In the simply supported planar elastica, each eigenvalue $P_n = n^2 \pi^2 B / L^2$ ($n \ge 1$) of the linearized problem is simple and gives rise to a global connected branch of nontrivial solutions preserved by nodal count, extending to arbitrarily large loads $P \to \infty$ without intersecting other branches.

**2. (Exact homoclinic loop under tension.)** On $s \in \mathbb{R}$ under axial tension $T > 0$ and constant twisting moment $M$ with $|M| < 2\sqrt{B T}$, the four Kirchhoff first integrals admit an exact localized homoclinic equilibrium decaying exponentially as $|s| \to \infty$ with curvature profile

$$
\kappa(s) = 2\lambda \operatorname{sech}(\lambda s), \qquad \lambda = \sqrt{\frac{T}{B} - \frac{M^2}{4 B^2}} > 0.
$$

**3. (Closed-rod topological conservation.)** For any smooth closed simple non-self-intersecting framed rod, the integer linking number $\mathrm{Lk} \in \mathbb{Z}$ is invariant under ambient isotopy and equals the sum of total twist and centerline writhe, $\mathrm{Lk} = \mathrm{Tw} + \mathrm{Wr}$.

## Depends on

- [Euler buckling critical load and supercritical pitchfork post-buckling branch](euler-buckling-supercritical-pitchfork-bifurcation.md)
- [Greenhill helical buckling threshold of a twisted and compressed rod](greenhill-helical-buckling-of-twisted-rod.md)
- [Kirchhoff kinetic analogy and conserved first integrals](kirchhoff-kinetic-analogy-and-first-integrals.md)

## Proof depends on

- [Euler buckling critical load and supercritical pitchfork post-buckling branch](euler-buckling-supercritical-pitchfork-bifurcation.md)
- [Greenhill helical buckling threshold of a twisted and compressed rod](greenhill-helical-buckling-of-twisted-rod.md)
- [Kirchhoff kinetic analogy and conserved first integrals](kirchhoff-kinetic-analogy-and-first-integrals.md)

## Expansion

Decompose this frontier rod-mechanics umbrella into focused pages:

1. **Rabinowitz global bifurcation for the elastica:** State and prove global continuation and nodal-count preservation of the $n$-th buckled branch from $P_n = n^2 \pi^2 B / L^2$ via Leray–Schauder degree (Antman, Chapter 6).
2. **Exact homoclinic loop under tension and torque:** Derive the exact hyperbolic-secant curvature profile $\kappa(s) = 2\lambda \operatorname{sech}(\lambda s)$ from the four Kirchhoff first integrals when $|M| < 2\sqrt{B T}$ and compute the loop's end-shortening and energy.
3. **Călugăreanu–White–Fuller theorem and Michell ring instability:** State the link–twist–writhe identity $\mathrm{Lk} = \mathrm{Tw} + \mathrm{Wr}$ for closed framed ribbons and derive Michell's critical twist threshold $\tau_{\mathrm{cr}} = \frac{\sqrt{3} B}{C R}$ for buckling of a circular elastic ring of radius $R$.

## Sources

- S. S. Antman, *Nonlinear Problems of Elasticity*, 2nd ed., Applied Mathematical Sciences Vol. 107 (Springer, 2005), Chapter 6 (Global Bifurcation Problems for Strings and Rods), pp. 183–236, [doi:10.1007/0-387-27649-1](https://doi.org/10.1007/0-387-27649-1).
- M. Nizette and A. Goriely, "Towards a classification of Euler–Kirchhoff filaments", *Journal of Mathematical Physics* 40 (1999), 2830–2866, Section IV, [doi:10.1063/1.532731](https://doi.org/10.1063/1.532731).
- B. Audoly and Y. Pomeau, *Elasticity and Geometry: From Hair Curls to the Non-linear Response of Shells* (Oxford University Press, 2010), Chapter 3, Sections 3.5–3.7, [ISBN 978-0-19-850625-6](https://global.oup.com/academic/product/elasticity-and-geometry-9780198506256).
