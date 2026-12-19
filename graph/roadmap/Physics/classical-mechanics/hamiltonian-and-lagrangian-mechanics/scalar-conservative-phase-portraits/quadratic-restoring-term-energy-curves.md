# Energy curves for $f(x)=x-x^2$

Along each trajectory of $x'=y$, $y'=-x+x^2$, there is a constant $C$ such that

$$\tfrac12y^2+\tfrac12x^2-\tfrac13x^3=C.$$

Near $(0,0)$ the nonconstant trajectories are closed curves around that equilibrium, so it is a stable center. The other equilibrium, $(1,0)$, is a saddle.

## Depends on

- [Scalar conservative equation in the position–velocity plane](scalar-conservative-equation.md)
- [Common level set of $n$ functions on $\mathbb{R}^{2n}$](../../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/liouville-arnold-theorem/level-set.md): here there is one energy function on the plane.
- [Is Periodic Orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): the nearby nonconstant orbits around the center close up.
- [Is Stable](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-stable.md)
- [Is Saddle](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-saddle.md)

## Proof depends on

- [Linearizations for $f(x)=x-x^2$](quadratic-restoring-term-linearizations.md): the saddle has two real eigenvalues with opposite signs; the linearization at the origin alone does not settle the center case.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): on an arc where position is a local coordinate, the energy calculation uses $y'=y\,dy/dx$.
- [Square-root branches of the cubic energy level](quadratic-restoring-term-energy-branches.md): these formulas identify the upper and lower branches to be joined in the local closed-orbit argument.

## Expansion


The square-root formulas give the upper and lower branches of each energy level. For sufficiently small positive energy, show that the branches near the origin join at two turning points to form a closed component, that the flow traverses this component periodically, and that these loops trap nearby trajectories. This supplies the local argument behind Lebl, §8.2.4, Example 8.2.4, p. 362, and Figure 8.1, p. 353.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.12 (December 11, 2026), §8.2.4, pp. 361–362, especially Example 8.2.4, with §8.1.1–2, Examples 8.1.1–2 and Figures 8.1–2, pp. 352–355.
