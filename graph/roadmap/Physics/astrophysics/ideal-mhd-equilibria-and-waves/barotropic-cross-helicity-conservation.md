# Cross-helicity conservation for barotropic ideal MHD

Let $U\subseteq\mathbb R^3$ be open and $I$ a nonempty open time interval. On $U\times I$ let the density $\rho>0$, pressure $p>0$, velocity $u$ and magnetic induction $B$ be $C^1$, with $u,B$ vector-valued. Take a time-independent external gravitational potential $\Phi=\Phi(x)$ of class $C^1$ on $U$. Assume the mass, momentum and induction equations and the constraint $\nabla\cdot B=0$ of [ideal MHD](ideal-mhd-dynamics.md) hold pointwise, with constant permeability $\mu_0>0$ and gravitational acceleration $-\nabla\Phi$.

In place of the perfect-gas thermal equations, take a barotropic law $p=P(\rho)$ with $P\in C^1((0,\infty))$. Choose a pressure potential $w$ with $w'(r)=P'(r)/r$ for $r>0$.

**Theorem.** The cross-helicity density $q=u\cdot B$ satisfies the local balance

$$
\partial_t q+\nabla\cdot F=0,\qquad
F=q u+\left(\Phi+w(\rho)-\tfrac12 |u|^2\right)B.
$$

Fix a bounded domain $V$ with $C^1$ boundary and $\overline V\subset U$, independent of time. Write $n$ for its outward unit normal and $dS$ for surface area. If the net flux $\int_{\partial V} F\cdot n\,dS$ vanishes at every time in $I$, then the cross-helicity

$$
H_c(t)=\int_V u(x,t)\cdot B(x,t)\,d^3x
$$

is constant on $I$. In particular, it suffices that $u\cdot n=B\cdot n=0$ on $\partial V\times I$.

## Depends on

- [Ideal MHD equations for a compressible gas](ideal-mhd-dynamics.md)
- [Spatial divergence](../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-divergence.md)
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [$C^1$ boundary with outward unit normal](../../fields-electromagnetism/electrostatics/has-c1-boundary-with-normal.md)
- [Euclidean volume](../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)
- [Surface measure on the boundary](../../../Biology/biophysics/weak-cahn-hilliard-darcy-tumour-models/surface-measure.md)
- [Integration against a measure](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Curl in spatial coordinates](../../fields-electromagnetism/electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md)
- [Orthogonality of a cross product to its second factor](../../../LinearAlgebra/multilinear-algebra/cross-products-and-scalar-triple-products/inner-cross-self.md)
- [Product rule for partial derivatives](../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv-mul.md)
- [Chain rule](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md)
- [Heine–Borel theorem](../../../Topology/metric-spaces/heine-borel.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Length of a closed interval](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/closed-interval.md)
- [Product measure of a rectangle](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Monotonicity of a measure](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-mono.md)
- [Borel measurability of continuous functions](../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/continuous-maps-are-borel-measurable/borel-measurable.md)
- [Integrability of bounded measurable functions for a finite measure](../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integrable-of-bounded.md)
- [Integrability of constants for a finite measure](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md)
- [Differentiation under the integral sign](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md)
- [Divergence theorem on a bounded domain with $C^1$ boundary](../../../Analysis/real-functions/multivariable-calculus/integration-in-several-variables/divergence-theorem-on-a-bounded-domain-with-c1-boundary.md)
- [Mean value theorem](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- Ogilvie, G. I., [*Astrophysical fluid dynamics*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/astrophysical-fluid-dynamics/8B7C81A038428F3A4D5B7F27177FB7C0), J. Plasma Phys. 82 (2016), 205820301, §§2.5–2.6, p. 7 (gravity), §2.8, p. 9 (barotropic closure), §§3.1.5–3.2.1, p. 15, (3.23)–(3.30), §4.1, p. 20, (4.1)–(4.3) (fixed volume), and §4.3, pp. 22–23, (4.24)–(4.26) and the sentence after (4.26). We use the barotropic pseudoenthalpy of p. 81, between (11.101) and (11.102), rather than assuming uniform entropy.
- Webb, G. M.; Anco, S. C.; Meleshko, S. V.; Zank, G. P., [*Action principles and conservation laws for Chew–Goldberger–Low anisotropic plasmas*](https://www.cambridge.org/core/journals/journal-of-plasma-physics/article/action-principles-and-conservation-laws-for-chewgoldbergerlow-anisotropic-plasmas/C1444A4D14D078FE572D85EA770BB560), J. Plasma Phys. 88 (2022), 835880402, §2.4, p. 12, (2.58)–(2.60) with isotropic pressure, and the MHD limit after (2.63); §3.2, p. 18, after (3.21), and §7, p. 41, after (7.3a,b), for the prescribed potential $\Phi(x)$; §5.3, p. 28, (5.22b) for the integral; §6.1.1, p. 31, (6.12)–(6.14) for the flux through a stationary boundary; §7, p. 43, on locality for barotropic MHD. The $C^1$ assumptions specify the classical setting for the derivatives and flux integrals.
