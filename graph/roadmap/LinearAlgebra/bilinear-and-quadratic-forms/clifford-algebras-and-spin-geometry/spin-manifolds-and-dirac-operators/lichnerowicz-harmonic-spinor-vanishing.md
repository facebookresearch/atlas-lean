# Lichnerowicz vanishing theorem for harmonic spinors

On a closed connected Riemannian spin manifold of nonnegative scalar curvature, every harmonic spinor is parallel, and if the scalar curvature is positive at even a single point then no nonzero harmonic spinor exists.

Let $(M, g)$ be a compact, connected, oriented $n$-dimensional Riemannian spin manifold without boundary ($n \ge 2$) with scalar curvature $R_{\mathrm{scal}}$ and spin Dirac operator $D$. A section $\psi \in \Gamma^\infty(M, \Sigma M)$ is a **harmonic spinor** if $D\psi = 0$.

**Theorem (Lichnerowicz, 1963).**

1. **Nonnegative scalar curvature ($R_{\mathrm{scal}} \ge 0$ everywhere):** Integrating the Schrödinger–Lichnerowicz formula against $\psi$ yields the integral identity

$$
\int_M \|D\psi\|^2\, d\mathrm{vol}_g = \int_M \|\nabla^\Sigma \psi\|^2\, d\mathrm{vol}_g + \frac{1}{4}\int_M R_{\mathrm{scal}}\,\|\psi\|^2\, d\mathrm{vol}_g.
$$

Consequently, every harmonic spinor ($D\psi = 0$) is **parallel** ($\nabla^\Sigma \psi \equiv 0$) and has constant pointwise norm $\|\psi\|$.

2. **Strict vanishing:** If $R_{\mathrm{scal}} \ge 0$ everywhere on $M$ and $R_{\mathrm{scal}}(x_0) > 0$ at some point $x_0 \in M$, then $\ker(D) = \{0\}$ (there are no nonzero harmonic spinors). In even dimensions $n = 2m$, this implies in particular that the analytical index vanishes: $\operatorname{ind}(D^+) = 0$.

## Depends on

- [Atiyah–Singer spin Dirac operator and twisted Dirac operators](atiyah-singer-dirac-operator.md)
- [Scalar curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/scalar-curvature.md)

## Proof depends on

- [Schrödinger–Lichnerowicz formula for the spin Dirac operator](schrodinger-lichnerowicz-formula.md)
- [Principal symbol, ellipticity, and formal self-adjointness of the Dirac operator](dirac-operator-ellipticity-and-self-adjointness.md)

## Sources

- A. Lichnerowicz, *Spineurs harmoniques*, Comptes Rendus Acad. Sci. Paris 257 (1963), 7–9.
- H. B. Lawson and M.-L. Michelsohn, [*Spin Geometry*](https://doi.org/10.1515/9781400883912), Princeton University Press, 1989, Ch. II (pp. 77–165).
- T. Friedrich, [*Dirac Operators in Riemannian Geometry*](https://doi.org/10.1090/gsm/025), Graduate Studies in Mathematics 25, AMS, 2000, Ch. 3.
