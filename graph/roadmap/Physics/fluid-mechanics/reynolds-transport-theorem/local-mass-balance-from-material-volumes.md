# Local mass balance from mass conservation on material volumes

Let $U\subseteq\mathbb R^3$ be open and $I\subseteq\mathbb R$ an open interval, and let the velocity $u\colon U\times I\to\mathbb R^3$ and the density $\rho\colon U\times I\to\mathbb R$ be continuously differentiable. Suppose that every particle path is defined on all of $I$ and stays in $U$: for all $t_0\in I$ and $a\in U$ the solution $X$ of $\partial_tX(t)=u(X(t),t)$ with $X(t_0)=a$ is defined for every $t\in I$ and has its values in $U$. For $t_0\in I$ and an open ball $B$ with $\overline B\subseteq U$, the *material volume that is $B$ at time $t_0$* is $\Omega(t)=\{X(t): X\text{ a particle path with }X(t_0)\in B\}$ for $t\in I$.

If, for every $t_0\in I$ and every such ball $B$, the mass $\int_{\Omega(t)}\rho(x,t)\,dx$ of the material volume that is $B$ at time $t_0$ is the same for all $t\in I$, then

$$
\partial_t\rho+\partial_j(\rho u_j)=0\qquad\text{throughout }U\times I,
$$

with the sum over $j=1,2,3$. Only balls are needed, and the hypothesis is used only at the time $t_0$ at which the material volume is the ball.

## Depends on

- [Reynolds transport theorem for a region carried by a flow](reynolds-transport-theorem-volume-form.md), for the particle paths and the material volumes
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Bochner integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Reynolds transport theorem for a region carried by a flow](reynolds-transport-theorem-volume-form.md), with $f=\rho$ and $v=u$
- [Positive volume of Euclidean open balls](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/densities-of-euclidean-sets/positive-volume-of-euclidean-open-balls.md), for the localization

## Expansion

- Source check: compare with the derivation of the equation of continuity in the source below.

## Sources

- H. Lamb, *Hydrodynamics*, 6th ed., Cambridge University Press, 1932 (Dover reprint, 1945), Art. 7, equation (5), p. 6, for the equation of continuity, as background. The statement in this form and its proof are derived here.
