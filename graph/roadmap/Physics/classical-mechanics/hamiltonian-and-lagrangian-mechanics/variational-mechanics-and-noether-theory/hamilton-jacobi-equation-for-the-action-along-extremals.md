# Hamilton–Jacobi equation for the action along extremals

Fix an initial time $t_0$ and an initial position $q_0$ in a configuration coordinate chart, and let $L(q,v,t)$ be a smooth Lagrangian. An Euler–Lagrange trajectory is a $C^2$ path $\gamma$ with $\frac{d}{ds}\partial_{v^k}L(\gamma(s),\dot\gamma(s),s)=\partial_{q^k}L(\gamma(s),\dot\gamma(s),s)$ for each coordinate index $k$. Suppose a smooth family of Euler–Lagrange trajectories $\gamma_{q,t}$ joins $(q_0,t_0)$ to $(q,t)$ for final points and times in an open set with $t>t_0$. Assume that $\partial_v^2 L$ is nonsingular at each $(q,\dot\gamma_{q,t}(t),t)$, and put $p(q,t)=\partial_v L(q,\dot\gamma_{q,t}(t),t)$. Near each $(q,p(q,t),t)$ define $H(q,p,t)=p\cdot v-L(q,v,t)$, where $v$ is the local inverse of $v\mapsto\partial_v L(q,v,t)$ that sends $p(q,t)$ to the terminal velocity $\dot\gamma_{q,t}(t)$. Define the action on that family by

$$S(q,t)=\int_{t_0}^{t} L(\gamma_{q,t}(s),\dot\gamma_{q,t}(s),s)\,ds.$$

Then this endpoint-dependent action satisfies the classical Hamilton–Jacobi equation

$$\partial_t S(q,t)+H(q,\nabla_q S(q,t),t)=0.$$

The action is evaluated along the chosen smooth family, not along arbitrary paths, and no global choice through intersecting branches is required.

## Depends on

- [Legendre transform and hyperregular Lagrangians](legendre-transform-and-hyperregular-lagrangian.md): use the local inverse of the fiber derivative at fixed time; a global diffeomorphism is not required.
- [Euler–Lagrange equation](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/euler-lagrange-equation.md): the equations that define the trajectories, taken coordinate by coordinate.
- [Variational extremum](../../../../Analysis/convex-analysis-and-variations/calculus-of-variations/euler-lagrange-equation/is-variational-extremum.md): stationarity of the action with fixed endpoints gives the interior equations, taken coordinate by coordinate.

## Proof depends on

- [Parameter derivative of a fixed-interval integral](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): vary the trajectory at fixed integration variable $s$. Integration by parts produces the interior term $(\partial_q L-\dot p)\cdot\delta\gamma$, which vanishes on an extremal, leaving the terminal pairing $p\cdot\delta\gamma(t)$ since the initial point is fixed.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the integration by parts above is this theorem applied to the continuously differentiable product $s\mapsto p(s)\cdot\delta\gamma(s)$, whose derivative is $\dot p\cdot\delta\gamma+p\cdot\delta\dot\gamma$; since $\delta\gamma(t_0)=0$, only the terminal value $p\cdot\delta\gamma(t)$ remains.
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): varying the upper limit adds $L\,\delta t$. The endpoint constraint gives $\delta q=\delta\gamma(t)+\dot\gamma(t)\,\delta t$; combining the two contributions yields $dS=p\cdot dq-H\,dt$, hence the equation.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=328), snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.5.1, pp. 317–318: action, Euler–Lagrange equations and momenta (10.5.1)–(10.5.3), Legendre energy (10.5.4), and the fixed-initial-point action equation (10.5.8). Ivrii states the last equation without a proof; the variation of the final point and final time verifies it independently on a smooth branch.
