# Radial distance of reflection-coupled Langevin diffusions

Let $d\ge 1$, let $U\in C^2(\mathbb R^d,\mathbb R)$ have globally Lipschitz gradient, and let $B$ be a $d$-dimensional Brownian motion. Start the two overdamped Langevin diffusions at distinct $x,y\in\mathbb R^d$. In the reflection coupling, until their first meeting time $\tau$, write $Z_t=X_t-Y_t$, $r_t=\|Z_t\|_2$ and $e_t=Z_t/r_t$. The two noise increments are $\sqrt{2}\,dB_t$ and $\sqrt{2}(I_d-2e_te_t^{\mathsf T})\,dB_t$, respectively; after meeting the two processes coincide.

Before $\tau$, the scalar distance satisfies

$$
dr_t = 2\sqrt{2}\,dW_t - \langle e_t,\nabla U(X_t)-\nabla U(Y_t)\rangle\,dt,
\qquad dW_t=\langle e_t,dB_t\rangle.
$$

Here $W$ is a one-dimensional Brownian motion, with the unit-vector integrand extended by a fixed unit vector after $\tau$. More precisely, the differential identity is used only while $r_t>0$, or stopped before approaching zero.

If for each pair of distinct points the drift satisfies $\langle x-y,\nabla U(x)-\nabla U(y)\rangle\ge \kappa(\|x-y\|_2)\|x-y\|_2^2$, then for an increasing $C^1$ function $f$ on $[0,\infty)$ with locally absolutely continuous derivative on $(0,\infty)$, the drift of $f(r_t)$ before $\tau$ is bounded above by $4f''(r_t)-r_t\kappa(r_t)f'(r_t)$. The second derivative in this bound is understood almost everywhere.

## Depends on

- [Multidimensional Brownian motion](../../../../stochastic-calculus/construction-and-sample-paths-of-brownian-motion/multidimensional-brownian-motion.md)

## Proof depends on

- [Multidimensional Itô formula and covariation](../../../../stochastic-calculus/it-s-formula/multidimensional-ito-formula-and-covariation.md)

## Sources

- A. Eberle, *Reflection couplings and contraction rates for diffusions*, Probability Theory and Related Fields 166 (2016), 851–886, §1 (reflection coupling and difference process) and §4, (60)–(61), [DOI:10.1007/s00440-015-0673-1](https://doi.org/10.1007/s00440-015-0673-1), with diffusion matrix $\sqrt{2}I_d$ and Euclidean distance.
