# Uniqueness in law of stationary energy solutions to the stochastic Burgers equation

Stationary energy solutions of the one-dimensional stochastic Burgers equation are unique in law, and strong stationary solutions are distributional logarithmic derivatives of the unique multiplicative stochastic heat solution.

Let $\lambda \in \mathbb{R} \setminus \{0\}$, let $W$ be space-time white noise, and let $\eta$ be spatial white noise. Consider the stochastic Burgers equation on $\mathbb{R}$

$$
du_t = \Delta u_t\,dt + \lambda\,\partial_x u_t^2\,dt + \sqrt{2}\,\partial_x dW_t,
\qquad u_0 = \eta.
$$

**Theorem (uniqueness of stationary Burgers energy solutions).** The strong stationary solution is unique up to indistinguishability. For every $\sigma \in C_c^\infty(\mathbb{R})$ with $\sigma \geq 0$ and $\int_{\mathbb{R}} \sigma(x)\,dx = 1$, it is given by

$$
u_t = \lambda^{-1}\partial_x\log Z_t^{(\sigma)},
$$

where $Z^{(\sigma)}$ is the unique solution of

$$
dZ_t^{(\sigma)} = \Delta Z_t^{(\sigma)}\,dt
+ \sqrt{2}\lambda Z_t^{(\sigma)}\,dW_t,
\qquad
Z_0^{(\sigma)}(x) = \exp\!\left(\lambda\eta(\Theta_x^{(\sigma)})\right),
$$

and

$$
\Theta_x^{(\sigma)}(z)
:= \mathbf{1}_{(-\infty,x]}(z) - \int_z^\infty \sigma(y)\,dy.
$$

Consequently, any two stationary energy solutions have the same law in $C(\mathbb{R}_+,\mathcal{S}'(\mathbb{R}))$. The periodic stochastic Burgers equation on $\mathbb{T}^1$ has the analogous uniqueness in law and identification $u = \lambda^{-1}\partial_x\log Z$, with the mean-zero spatial primitive of periodic white noise as the initial logarithm.

## Depends on

- [Mollified Cole–Hopf map from stationary Burgers solutions to the stochastic heat equation](mollified-cole-hopf-map-from-burgers-to-the-stochastic-heat-equation.md)
- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Mollified Cole–Hopf map from stationary Burgers solutions to the stochastic heat equation](mollified-cole-hopf-map-from-burgers-to-the-stochastic-heat-equation.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Theorems 2.4 and 2.13, [AMS](https://doi.org/10.1090/jams/889).
