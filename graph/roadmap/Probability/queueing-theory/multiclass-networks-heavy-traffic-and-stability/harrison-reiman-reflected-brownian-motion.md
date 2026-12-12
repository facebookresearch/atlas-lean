# Harrison-Reiman reflected Brownian motion in the orthant

For reflection matrices of network type, the Skorokhod problem in the orthant has a unique Lipschitz solution, which defines reflected Brownian motion.

**Theorem (Harrison–Reiman).** Let $P$ be a $d\times d$ matrix with nonnegative entries and spectral radius strictly less than one, and let $R=I-P^\top$. For every $x\in C([0,\infty);\mathbb R^d)$ with $x(0)\ge0$ there is a unique pair $(z,y)$ of continuous functions with

$$z=x+Ry,\qquad z(t)\in[0,\infty)^d\ \text{for all }t,$$

$y(0)=0$, each $y_i$ nondecreasing, and $y_i$ increasing only at times $t$ when $z_i(t)=0$. The map $x\mapsto(z,y)$ is Lipschitz continuous for the uniform norm on every $[0,T]$. Applied to the paths of a $d$-dimensional Brownian motion with drift started in the orthant, it defines reflected Brownian motion in the orthant with reflection matrix $R$.

## Expansion

Reformulate the Skorokhod problem as the fixed-point equation y_i(t) = sup over s <= t of [(P^T y(s))_i - x_i(s)]^+ for each coordinate, obtained from z = x + y - P^T y and the complementarity condition. Show the map is a contraction in a suitable weighted sup norm on [0, T] thanks to the spectral radius condition on P. Deduce existence, uniqueness and Lipschitz continuity of the solution map, and define reflected Brownian motion by applying it to Brownian paths.

## Depends on

- [Multidimensional Brownian motion](../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)
- [Lévy's identity for reflected Brownian motion and local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)

## Proof depends on

- [Lévy's identity for reflected Brownian motion and local time](../../stochastic-calculus/one-dimensional-diffusions/brownian-local-time-and-excursions/levy-identity-reflected-brownian-motion-and-local-time.md)

## Sources

- J. M. Harrison and M. I. Reiman, Reflected Brownian motion on an orthant, Annals of Probability 9 (1981), 302-308, <https://doi.org/10.1214/aop/1176994471>.
