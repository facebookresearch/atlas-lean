# Mollified Cole–Hopf map from stationary Burgers solutions to the stochastic heat equation

A strong stationary solution of the one-dimensional stochastic Burgers equation can be integrated in space, mollified, and exponentiated so that, after a scalar correction independent of space, the limit solves the linear multiplicative stochastic heat equation.

Let $\lambda \in \mathbb{R} \setminus \{0\}$, let $W$ be space-time white noise, and let $u$ be a strong stationary solution of

$$
du_t = \Delta u_t\,dt + \lambda\,\partial_x u_t^2\,dt + \sqrt{2}\,\partial_x dW_t,
\qquad u_0 = \eta,
$$

where $\eta$ is spatial white noise. Fix $\sigma \in C_c^\infty(\mathbb{R})$ with $\sigma \geq 0$ and $\int_{\mathbb{R}} \sigma(x)\,dx = 1$, and set

$$
\Theta_x(z) := \mathbf{1}_{(-\infty,x]}(z) - \int_z^\infty \sigma(y)\,dy,
\qquad h_t^\sigma(x) := u_t(\Theta_x).
$$

Define the zero-quadratic-variation process

$$
Q_t := -\left(\int_0^t u_s^{\diamond 2}\,ds\right)(\sigma)
+ \|\sigma\|_{L^2}^2 t
+ \lambda^{-1}\int_0^t u_s(\partial_x\sigma)\,ds
$$

and the scalar process

$$
X_t := \sqrt{2}\lambda W_t(\sigma)
+ \left(-\frac{\lambda^4}{12} + \lambda^2\|\sigma\|_{L^2}^2\right)t
- \lambda^2 Q_t.
$$

**Proposition (Cole–Hopf map).** The random field

$$
Z_t(x) := \exp\!\left(X_t + \lambda h_t^\sigma(x)\right)
$$

is the unique solution of the linear multiplicative stochastic heat equation

$$
dZ_t = \Delta Z_t\,dt + \sqrt{2}\lambda Z_t\,dW_t,
\qquad Z_0(x) = \exp\!\left(\lambda\eta(\Theta_x)\right).
$$

Moreover,

$$
u_t = \lambda^{-1}\partial_x \log Z_t
$$

in the distributional sense. The construction is obtained by taking the limit of the mollified exponential and using that its martingale remainder vanishes, its deterministic renormalization converges to $\lambda^2/12$, and its remaining zero-quadratic-variation term converges to $Q$.

## Depends on

- [Construction and time regularity of the stationary Burgers nonlinearity](construction-and-time-regularity-of-the-burgers-nonlinearity.md)
- [Stationary energy solutions of the 1D stochastic Burgers equation](stationary-1d-stochastic-burgers-and-energy-solutions.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Construction and time regularity of the stationary Burgers nonlinearity](construction-and-time-regularity-of-the-burgers-nonlinearity.md)
- [Itô trick and Kipnis–Varadhan $H_{-1}$ bound for stationary processes](ito-trick-and-generator-resolvent-equation.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](../../stochastic-heat-equation-and-kpz/cole-hopf-solution-of-the-kpz-equation.md)

## Sources

- M. Gubinelli and N. Perkowski, *Energy solutions of KPZ are unique*, J. Amer. Math. Soc. 31 (2018), 427–471, Section 4.1 and Lemmas 4.1–4.3, [AMS](https://doi.org/10.1090/jams/889).
