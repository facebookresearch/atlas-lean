# Existence and uniqueness of weak solutions in linear elastostatics

This node covers the weak formulation of the mixed displacement-traction problem of linear elasticity. Let $\Omega \subset \mathbb{R}^3$
be a bounded connected open set with Lipschitz boundary, split as $\partial\Omega = \overline{\Gamma_D} \cup \overline{\Gamma_N}$ with $\Gamma_D$ of
positive surface measure. Let the elasticity tensor $\mathbb{C}(x)$ be measurable and bounded, with the symmetries
$\mathbb{C}_{ijkl} = \mathbb{C}_{jikl} = \mathbb{C}_{klij}$, and uniformly positive definite on symmetric matrices:
$\mathbb{C}(x)\varepsilon : \varepsilon \ge c_0 |\varepsilon|^2$ for some $c_0 > 0$. Let $f \in L^2(\Omega)^3$ and $g \in L^2(\Gamma_N)^3$, and
$V = \{v \in H^1(\Omega)^3 : v = 0 \text{ on } \Gamma_D\}$. Then there is exactly one $u \in V$ with

$$\int_\Omega \mathbb{C}\,\varepsilon(u) : \varepsilon(v)\,dx = \int_\Omega f\cdot v\,dx + \int_{\Gamma_N} g\cdot v\,dA \quad \text{for all } v \in V,$$

where $\varepsilon(v) = \tfrac12(\nabla v + \nabla v^{\mathsf T})$, and $u$ is the unique minimizer over $V$ of the total potential energy.

## Depends on

- [Existence and uniqueness of weak solutions](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/exists-unique-weak-solution.md)
- [Bounded Lipschitz domain](../../../Analysis/partial-differential-equations/elliptic-equations/regularity-of-domain-boundaries/is-bounded-lipschitz-domain.md)
- [Sobolev space $H^1$](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/mem-h1-on.md): each displacement component and its weak first derivatives.
- [Small strain tensor](cauchy-stress-small-strain-and-mohr-s-circle/small-strain.md): the symmetric part of the weak displacement gradient.
- [Euclidean Hausdorff measure](../../../Geometry/euclidean-geometry/area-and-volume/euclidean-hausdorff-measure/normalising-hausdorff-measure.md): two-dimensional surface area on the boundary.
- [The space $L^p$ of a measure](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the loads use $p=2$ with volume and surface measure, respectively.
- [Sobolev trace on bounded Lipschitz domains](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-trace-inequality-on-lipschitz-domains.md): the trace on $\Gamma_D$ in the definition of $V$ and on $\Gamma_N$ in the traction integral.
- [Energy of a bilinear form and a load](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/energy.md): the total potential energy is $B(v,v)/2-L(v)$, with $B$ and $L$ the left and right sides of the weak equation.

## Proof depends on

- [Completeness of Sobolev spaces](../../../Analysis/function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): the ambient Hilbert space for the closed trace subspace $V$.
- [Cauchy–Schwarz inequality](../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): the volume and boundary pairings, with the $L^2$ trace bound for the traction load.
- [Korn’s inequality for partially fixed displacements](korn-inequality-for-partially-fixed-displacements.md) and [the corresponding Poincaré inequality](poincare-inequality-for-partially-fixed-displacements.md): control of the full $H^1$ norm by the strain on $V$.
- [Existence by Lax–Milgram](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/exists-variational-solution.md) and [uniqueness for coercive forms](../../../Analysis/numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/eq-of-forall-bilin.md): the variational equation for $B$ and $L$ on $V$.
- [Dirichlet’s principle](../../../Analysis/partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-min-on-energy-iff.md): the minimizer characterization for a symmetric nonnegative form.

## Expansion

The derivation of the weak form from the balance law and the constitutive law for smooth solutions is a separate node. Specify the boundary partition up to sets of surface measure zero and the passage from smooth test fields to $V$. Compare the [virtual work identity on a box](../elasticity-boundary-value-problems/the-weak-bar-problem-and-virtual-work-on-a-box/virtual-work-box.md) for smooth test fields.

## Sources

- P. G. Ciarlet, *Mathematical Elasticity, Volume I: Three-Dimensional Elasticity*, North-Holland, 1988, for the weak formulation, Korn's inequality and existence.
- J.-L. Guermond, *Mathematical Theory of Finite Elements*, MATH 661 lecture notes, Texas A&M University, Fall 2025, [Chapter 3, Theorem 3.10, p. 29](https://people.tamu.edu/~guermond/M661_FALL_2025/chap03.pdf#page=5), for the bounded trace, and [Chapter 53, §§53.2.1–53.2.2, after (53.3) and before (53.7), pp. 393, 395](https://people.tamu.edu/~guermond/M661_FALL_2025/chap53.pdf#page=3), for the Poincaré and Korn inequalities on the displacement space, not the general elasticity tensor problem.
