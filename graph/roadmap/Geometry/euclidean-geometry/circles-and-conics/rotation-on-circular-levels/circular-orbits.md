# Circular orbits of a positive multiple of the rotation field

Let $b\ge 0$ and $U=\{x\in\mathbb R^2:|x|>b\}$. For a smooth function $\mu:U\to(0,\infty)$ consider the differential equation

$$
x'=2\mu(x)Jx,\qquad J(x_1,x_2)=(-x_2,x_1).
$$

For every $R>b$ the circle $C_R=\{x:|x|=R\}$ is one periodic orbit. More precisely, for any $p\in C_R$ the maximal solution $\gamma$ with $\gamma(0)=p$ is defined on all of $\mathbb R$, has image $C_R$ and has a least positive period $T$: the smallest $T>0$ with $\gamma(t+T)=\gamma(t)$ for all $t\in\mathbb R$.

## Depends on

- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): smoothness of $\mu$ on the exterior region.
- [Extensions and maximal solutions of an ordinary differential equation](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/extensions-and-maximal-solutions.md): the solution through $p$ on its full interval.
- [Periodic orbit](../../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md): a nonconstant global solution with a positive period.

## Proof depends on

- [Local Lipschitz continuity on an open set](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/locally-lipschitz-on-of-is-open.md): regularity of the smooth field.
- [Picard–Lindelöf theorem](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md): local existence and uniqueness, including after a return to $p$.
- [Fréchet derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): differentiate along the trajectory.
- [Strict derivative of the squared norm](../../../../Analysis/hilbert-spaces/derivatives-of-the-norm/has-strict-fderiv-at-norm-sq.md): constancy of the radius.
- [Heine–Borel theorem](../../../../Topology/metric-spaces/heine-borel.md): compactness of $C_R$.
- [Compact return criterion for extending an ODE solution](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md): continuation in both time directions.
- [Minimum on a compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): a positive lower bound for the angular speed on $C_R$.
- [Derivative of an interval integral](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the accumulated angle as a function of time.
- [Derivative of the complex exponential](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): motion in the angular parameter.
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): strict increase and a lower bound for the angle gained.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md): attainment of every angle through one full turn.
- [Equality of unit-circle exponentials](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/equality-of-unit-circle-exponentials.md): the first return to the initial point.

## Sources

- A. Cima, A. Gasull and V. Mañosa, [*On Poncelet’s Maps*](https://arxiv.org/abs/0812.2588v1), *Computers & Mathematics with Applications* 60 (2010), 1457–1464, arXiv v1, §3.4, Theorem 6, p. 10 (the periodic orbit clause with $F$ the identity and $V(x)=|x|^2$); §4, pp. 11–12, for this choice of $V$.
- A. Cima, A. Gasull and V. Mañosa, [*Studying discrete dynamical systems through differential equations*](https://arxiv.org/abs/math/0702121v2), *Journal of Differential Equations* 244 (2008), arXiv v2, §3, proof of Theorem 1(b), p. 12, for the least positive period convention.
