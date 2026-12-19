# Superposition on a bounded domain

Let $\rho_t$ be narrowly continuous probability measures on $\overline\Omega$ for $0\le t\le1$, where $\Omega\subset\mathbb R^d$ is a bounded open domain. Suppose $\rho=dt\otimes\rho_t$ and $m=v\rho$ satisfy the homogeneous no-flux equation for a measurable field $v$ with $\int_X|v|^2\,d\rho<\infty$.

There is a Borel probability on $C([0,1];\mathbb R^d)$ with the uniform topology whose pushforward by evaluation at each $t$ is $\rho_t$. It is concentrated on absolutely continuous paths $\gamma$ lying in $\overline\Omega$ at every time, with square-integrable derivative satisfying $\dot\gamma(t)=v(t,\gamma(t))$ almost everywhere.

## Depends on

- [The homogeneous transport regularizer](the-homogeneous-transport-regularizer.md)
- [Continuous slices of a transport solution](continuous-slices-of-a-transport-solution.md)
- [Distributional solutions of the continuity equation](../../geometric-and-dynamic-optimal-transport/continuity-equation-weak-solutions.md)

## Proof depends on

- [Ambrosio's superposition principle for the continuity equation](../../geometric-and-dynamic-optimal-transport/superposition-principle-continuity-equation.md): the whole-space lifting used after extension by zero.

## Expansion

Check the whole-space equation after extension by zero and show that the path measure is concentrated on curves staying in the closed spatial domain.

## Sources

- K. Bredies, M. Carioni, S. Fanzon and F. Romero, [*On the extremal points of the ball of the Benamou–Brenier energy*](https://www.silviofanzon.com/assets/pdf/journal/2021-Bre-Car-Fan-Rom.pdf), Bull. London Math. Soc. 53 (2021), §3.1, Theorem 7 and (14)–(16), pp. 1441–1442, including the reference there to Ambrosio, Gigli and Savaré, Theorem 8.2.1.
