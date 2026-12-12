# Curl-energy action for a spatial vector potential

Let $u(t,x)$ be a smooth real three-component field on the closure of a bounded spacetime box $I\times\Omega$ with $\Omega\subset\mathbb R^3$. Fix $c>0$ and consider the action

$$ S[u]=\frac12\int_I\!\int_\Omega \left(|\partial_tu|^2-c^2|\nabla\times u|^2\right)\,dx\,dt. $$

Stationarity under every smooth vector variation supported in the interior is equivalent to the equation

$$\partial_t^2u+c^2\nabla\times(\nabla\times u)=0.$$

Only the spatial vector potential is varied. This interior equation does not impose a boundary condition or a divergence constraint on the initial velocity.

## Depends on

- [Curl from coordinate derivatives](../electromagnetic-fields-and-waves/separable-vacuum-maxwell-fields/space-curl.md): take the spatial curl on each fixed time slice.
- [Test function on an open set](../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): each component of a test variation is smooth with compact support inside the box.

## Proof depends on

- [Strict derivative of the squared norm](../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): along $u+sv$ the first variation is the integral of $u_t\cdot v_t-c^2(\nabla\times u)\cdot(\nabla\times v)$.
- [Integration by parts on `ℝⁿ`](../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): time integration by parts gives minus the acceleration. Spatial integration by parts in each curl component changes the derivative sign, and exchanging the two alternating indices supplies a second minus sign. Thus moving the curl from the test to the field preserves the sign.
- [Extension lemma for smooth functions](../../../Geometry/differential-geometry/differentiable-manifolds/smooth-bump-functions-and-partitions-of-unity/exists-cont-mdiff-eq-on-tsupport-subset.md): if one component of the smooth residual were nonzero, a nonnegative cutoff supported where it has strict sign, used in that component alone, would contradict stationarity.

## Related topics

- [Maxwell's equations in the Lorenz gauge are wave equations for the potentials](lorenz-gauge-wave-equations.md): uses a scalar and a vector potential with a gauge condition; the curl-energy action here varies only a vector field.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=332), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.2, Example 10.5.5, printed p. 322, (10.5.33)–(10.5.34). These two displays give the action with spatial curl and its Euler–Lagrange equation.
