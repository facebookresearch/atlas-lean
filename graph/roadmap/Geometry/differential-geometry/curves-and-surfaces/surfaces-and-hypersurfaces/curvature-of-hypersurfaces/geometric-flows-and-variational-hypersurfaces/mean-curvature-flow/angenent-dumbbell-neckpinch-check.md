# Hypothesis-removal check: Angenent's dumbbell neckpinch under MCF

Dropping convexity from Huisken's theorem in any dimension $n \ge 2$ destroys convergence to a round point: a smooth embedded dumbbell-shaped $n$-sphere with a sufficiently thin neck develops a local curvature blow-up (neckpinch) in finite time while its enclosed volume remains strictly positive.

Fix any dimension $n \ge 2$. There exists a smooth, compact, connected, rotationally symmetric hypersurface $M_0^n \subset \mathbb{R}^{n+1}$ diffeomorphic to the $n$-sphere $S^n$ (a nonconvex **dumbbell** consisting of two large spherical lobes joined by a sufficiently thin cylindrical neck) such that its maximal smooth mean curvature flow $M_t \subset \mathbb{R}^{n+1}$ on $[0, T_{\mathrm{pinch}})$ satisfies:

1. (**Local curvature blow-up.**) $T_{\mathrm{pinch}} < \infty$ and $\limsup_{t \to T_{\mathrm{pinch}}^-} \sup_{M_t} |A|^2 = +\infty$, with curvature blowing up along the shrinking neck.
2. (**Strictly positive remaining volume.**) Letting $\Omega_t \subset \mathbb{R}^{n+1}$ denote the bounded region enclosed by $M_t$, there exists a constant $\delta_0 > 0$ such that

$$\operatorname{Vol}_{n+1}(\Omega_t) \ge \delta_0 > 0 \qquad \text{for all } t \in [0, T_{\mathrm{pinch}}),$$

so the hypersurface does not shrink to a point at its first singular time.

**Barrier proof via Angenent's shrinking torus.** Let $\Sigma_{\mathrm{Ang}} \subset \mathbb{R}^{n+1}$ be Angenent's embedded self-shrinking torus ($S^1 \times S^{n-1}$) whose homothetic MCF $T_t = \sqrt{T_{\mathrm{torus}} - t}\,\Sigma_{\mathrm{Ang}}$ vanishes at the origin at time $T_{\mathrm{torus}} > 0$. Construct $M_0^n$ so that its thin neck threads through the central hole of $T_0$ disjointly from $T_0$, while its two lobes lie outside $T_0$ and each encloses a round $n$-sphere $S^n(R_{\mathrm{lobe}})$ whose MCF extinction time $T_{\mathrm{lobe}} = R_{\mathrm{lobe}}^2 / (2n)$ satisfies $T_{\mathrm{lobe}} > T_{\mathrm{torus}}$. By the avoidance principle, the shrinking torus $T_t$ forces a finite-time singularity at some $T_{\mathrm{pinch}} \le T_{\mathrm{torus}}$ (and for rotationally symmetric dumbbells, Altschuler–Angenent–Giga 1995 prove that the blow-up occurs locally along the neck while the lobes remain smooth), whereas the two interior spheres remain inside $\Omega_t$ up to $T_{\mathrm{pinch}}$ and bound the enclosed volume below by

$$\operatorname{Vol}_{n+1}(\Omega_t) \ge 2\,\operatorname{Vol}_{n+1}\!\left(B^{n+1}\!\left(\sqrt{R_{\mathrm{lobe}}^2 - 2n T_{\mathrm{torus}}}\right)\right) > 0.$$

This demonstrates that the convexity hypothesis in Huisken's theorem cannot be omitted for $n \ge 2$, in contrast with Grayson's theorem for $n = 1$ (where every smoothly embedded closed plane curve becomes convex before shrinking to a round point).

## Depends on

- [Huisken's convergence theorem for convex hypersurfaces under MCF](huisken-convex-hypersurface-convergence.md)
- [Type I and Type II singularities and self-shrinkers of MCF](mcf-singularity-types-and-self-shrinkers.md)
- [Worked capstone: exact Ricci flow and mean curvature flow on the round n-sphere](round-sphere-ricci-and-mcf-capstone.md)

## Proof depends on

- [Evolution of metric, mean curvature, and second fundamental form along MCF](mcf-curvature-evolution.md)
- [Type I and Type II singularities and self-shrinkers of MCF](mcf-singularity-types-and-self-shrinkers.md)
- [Worked capstone: exact Ricci flow and mean curvature flow on the round n-sphere](round-sphere-ricci-and-mcf-capstone.md)

## Sources

- M. A. Grayson, [*A short note on the evolution of a surface by its mean curvature*](https://doi.org/10.1215/S0012-7094-89-05825-0), Duke Math. J. 58 (1989), 555–558, Main Theorem.
- S. B. Angenent, [*Shrinking doughnuts*](https://doi.org/10.1007/978-1-4612-0393-3_2), in *Nonlinear Diffusion Equations and Their Equilibrium States, 3*, Birkhäuser, 1992, 21–38, §§1–2, Theorem 1 and Corollary.
- S. Altschuler, S. B. Angenent, and Y. Giga, [*Mean curvature flow through singularities for surfaces of rotation*](https://doi.org/10.1007/BF02921800), J. Geom. Anal. 5 (1995), 293–358, §7.
