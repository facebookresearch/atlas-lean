# Stationary action for ideal MHD

Let $A\subset\mathbb R^3$ be a bounded open set of fluid labels and $t_0<t_1$. Let $a\mapsto x(a,t)$ be a smooth diffeomorphism onto its image for each $t\in[t_0,t_1]$, with $x(a,t_0)=a$. Put $F=D_a x$ and $J=\det F>0$. Fix initial density $\rho_0>0$, specific entropy $s_0$ and divergence-free magnetic field $B_0$ on $A$. Use smooth data and maps up to the boundary, with both positivity conditions holding there too.

In ideal magnetohydrodynamics (MHD) the velocity $u$, density $\rho$, specific entropy $s$ and magnetic field $B$ at $x(a,t)$ are $\partial_t x$, $\rho_0/J$, $s_0$ and $FB_0/J$, respectively. Let $e(v,s)$ be the smooth specific internal energy at specific volume $v=1/\rho$, with pressure $p=-\partial_v e$. Take a smooth prescribed potential $\Phi(x)$, without self-gravity, and constant magnetic permeability $\mu_0>0$. Define

$$
S[x]=\int_{t_0}^{t_1}\int_A
\left\{\rho_0\left[\tfrac12|\partial_t x|^2-\Phi(x)-e(J/\rho_0,s_0)\right]
-\frac{|FB_0|^2}{2\mu_0 J}\right\}\,d^3a\,dt.
$$

**Theorem.** The action is stationary, meaning $\left.\frac{d}{d\epsilon}S[x+\epsilon h]\right|_{\epsilon=0}=0$ for every smooth vector field $h$ compactly supported in $A\times(t_0,t_1)$, if and only if the following momentum equation holds in the spacetime interior in spatial coordinates:

$$
\rho(\partial_t+u\cdot\nabla)u=-\rho\nabla\Phi+\nabla\cdot T,
\qquad T=-\left(p+\frac{|B|^2}{2\mu_0}\right)I+\frac{B\otimes B}{\mu_0}.
$$

Here $I$ is the identity matrix, $(B\otimes B)_{ij}=B_iB_j$ and $(\nabla\cdot T)_i=\sum_{j=1}^3\partial_jT_{ij}$.

## Depends on

- [Lagrangian displacement](lagrangian-displacement.md) — the material map and its transported fields.
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md) — the action integral.
- [Test functions on an open set](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) — components of the allowed variations.
- [Spatial gradient](../../../Probability/stochastic-calculus/fokker-planck-equation/grad.md) — the gravitational force per unit mass with a minus sign.

## Proof depends on

- [Differentiation under the integral sign](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md) — first variation of the integral.
- [Derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md) — the kinetic and magnetic energy derivatives.
- [Jacobi's formula](../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/jacobi-s-formula/jacobi-det-derivative.md) — the determinant derivative in terms of the adjugate.
- [Chain rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) — derivatives in material and spatial coordinates.
- [Symmetry of mixed partials](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md) — commutation of second coordinate derivatives.
- [Integration by parts](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md) — the compactly supported test-function identity.
- [Smooth separation of closed sets](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/smooth-partition-of-unity/smooth-separation-of-disjoint-closed-sets.md) — localized smooth tests.

## Sources

- [G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301, accepted manuscript, §§10.1–10.4, especially (10.8)–(10.9), (10.15) and (10.17)–(10.29), pp. 54–57][ogilvie2016afd]. The variations specify only the interior Euler–Lagrange equation.

[ogilvie2016afd]: https://arxiv.org/abs/1604.03835v1
