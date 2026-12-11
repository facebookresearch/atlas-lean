# McKean's FKPP representation for the maximum of branching Brownian motion

The upper-tail distribution function $u(t, x) = \mathbb{P}(M_t \ge x)$ of the maximum of standard binary branching Brownian motion solves the Fisher–Kolmogorov–Petrovsky–Piskunov equation with Heaviside initial data.

Let $(X_u(t))_{u \in \mathcal{N}(t)}$ be standard one-dimensional binary branching Brownian motion started from one particle at $0$, and let $f : \mathbb{R} \to [0, 1]$ be any Borel-measurable function. Define the multiplicative functional

$$
u(t, x) = 1 - \mathbb{E}\!\left[\prod_{u \in \mathcal{N}(t)} \bigl(1 - f(x + X_u(t))\bigr)\right] \qquad (t \ge 0,\ x \in \mathbb{R}).
$$

Then $u(t, x) \in [0, 1]$ is smooth on $(0, \infty) \times \mathbb{R}$, solves the **Fisher–Kolmogorov–Petrovsky–Piskunov (FKPP) reaction–diffusion equation**

$$
\partial_t u = \frac{1}{2} \partial_x^2 u + u(1 - u) \qquad (t > 0,\ x \in \mathbb{R}),
$$

and satisfies $\lim_{t \downarrow 0} u(t, x) = f(x)$ at every continuity point of $f$ (and Lebesgue-almost everywhere on $\mathbb{R}$), being the unique $[0, 1]$-valued solution with this initial trace. In particular, choosing the Heaviside step function $f(x) = \mathbf{1}_{(-\infty, 0]}(x)$ and using the joint reflection symmetry $(-X_u(t))_u \stackrel{d}{=} (X_u(t))_u$ of branching Brownian motion yields

$$
u(t, x) = \mathbb{P}(M_t \ge x) \qquad (t \ge 0,\ x \in \mathbb{R}).
$$

## Depends on

- [One-dimensional binary branching Brownian motion](branching-brownian-motion.md)

## Proof depends on

- [One-dimensional binary branching Brownian motion](branching-brownian-motion.md)

## Sources

- H. P. McKean, *Application of Brownian motion to the equation of Kolmogorov–Petrovskii–Piskunov*, Comm. Pure Appl. Math. 28(3) (1975), 323–331, Section 2, [Wiley](https://doi.org/10.1002/cpa.3160280302).
- A. Bovier, *Gaussian Processes on Trees: From Spin Glasses to Branching Brownian Motion*, Cambridge University Press (2017), [Cambridge University Press](https://doi.org/10.1017/9781316675779).
