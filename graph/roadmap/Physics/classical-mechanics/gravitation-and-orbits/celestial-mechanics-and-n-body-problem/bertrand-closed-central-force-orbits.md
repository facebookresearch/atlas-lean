# Bertrand's theorem on closed central-force orbits

Among all central force laws, only Newtonian attraction and the isotropic harmonic oscillator have the property that every bounded orbit is closed. The proof combines the apsidal-angle integral, its value for nearly circular orbits and its limits at the extremes of energy.

Setting: a particle of unit mass in $\mathbb{R}^3$ moving under $\ddot x = -V'(|x|)\,x/|x|$ with a potential $V \in C^3((0,\infty))$; angular momentum $M = |x\times\dot x|$ and energy $E = \frac{1}{2}|\dot x|^2 + V(|x|)$ are conserved and the motion is planar; for a bounded noncircular orbit with pericentre $r_{\min}$ and apocentre $r_{\max}$ the apsidal angle is

$$
\Phi(E,M) = \int_{r_{\min}}^{r_{\max}} \frac{M\,dr}{r^2\sqrt{2(E - V(r)) - M^2/r^2}} .
$$

**Theorem (Bertrand 1873).** Suppose some bounded noncircular orbit exists and every bounded orbit is closed. Then, up to an additive constant, either $V(r) = -k/r$ or $V(r) = kr^2$ for some $k>0$. Conversely, for these two potentials every bounded orbit is closed, with $\Phi = \pi$ and $\Phi = \pi/2$ respectively.

## Depends on

- [Vis-viva equation](../two-body-orbits-vis-viva-impulses-and-the-eccent/vis-viva.md)

## Proof depends on

None.

## Expansion

1. Reduce to a one-degree-of-freedom radial motion with effective potential $V_{\rm eff}(r) = V(r) + M^2/(2r^2)$ and derive the formula for $\Phi$.
2. Prove that a bounded orbit is closed if and only if $\Phi/\pi$ is rational, so that continuity of $\Phi$ forces $\Phi$ to be constant on each connected component of the set of bounded noncircular orbits (the set need not be connected when $V_{\mathrm{eff}}$ has several wells).
3. Compute the nearly circular limit $\Phi_{\rm cir} = \pi\sqrt{V'(r)/(3V'(r) + rV''(r))}$ and deduce $V' \propto r^{\beta^2 - 3}$ for a constant $\beta>0$, that is $V \propto r^{\beta^2-2}$ or $V \propto \ln r$.
4. Evaluate the limits of $\Phi$ as $E \to \infty$ (for growing power laws) and as $E \to 0^-$ (for decaying power laws) and equate them with $\pi/\beta$, forcing $\beta = 2$ or $\beta = 1$.
5. Verify closedness for the Kepler and harmonic potentials directly.

## Sources

- J. Bertrand, "Théorème relatif au mouvement d'un point attiré vers un centre fixe", Comptes Rendus de l'Académie des Sciences 77 (1873), 849–853.
- V. I. Arnold, Mathematical Methods of Classical Mechanics, 2nd ed., Graduate Texts in Mathematics 60, Springer, New York, 1989, doi:10.1007/978-1-4757-2063-1. Chapter 2, motion in a central field, with the problems leading to Bertrand's theorem.
