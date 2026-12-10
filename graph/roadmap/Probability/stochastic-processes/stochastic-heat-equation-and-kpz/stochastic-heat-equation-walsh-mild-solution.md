# Existence and uniqueness of Walsh mild solutions to the 1D stochastic heat equation

For globally Lipschitz $\sigma : \mathbb{R} \to \mathbb{R}$ and bounded measurable initial data $u_0$, the 1D stochastic heat equation $\partial_t u = \frac{1}{2}\partial_{xx} u + \sigma(u)\xi$ admits a unique adapted Walsh mild solution, jointly Hölder continuous of orders $< 1/4$ in time and $< 1/2$ in space.

Let $p_t(x) = (2\pi t)^{-1/2} e^{-x^2/(2t)}$ ($t > 0, x \in \mathbb{R}$) be the one-dimensional heat kernel, let $\xi$ be Gaussian space-time white noise on $[0, \infty) \times \mathbb{R}$, let $\sigma : \mathbb{R} \to \mathbb{R}$ be globally Lipschitz ($|\sigma(u) - \sigma(v)| \le L|u - v|$), and let $u_0 : \mathbb{R} \to \mathbb{R}$ be bounded and Borel measurable. Then there exists a unique (up to modification) predictable random field $(u(t, x))_{t \ge 0, x \in \mathbb{R}}$ satisfying $\sup_{0 \le t \le T, x \in \mathbb{R}} \mathbb{E}[u(t, x)^2] < \infty$ for every $T > 0$ that solves the **Walsh mild formulation**

$$
u(t, x) = \int_{\mathbb{R}} p_t(x - y) u_0(y)\, dy + \int_0^t \int_{\mathbb{R}} p_{t - s}(x - y)\, \sigma\bigl(u(s, y)\bigr)\, \xi(ds, dy)
$$

almost surely for each $(t, x) \in (0, \infty) \times \mathbb{R}$. Because the heat-kernel $L^2$ integral satisfies $\iint_{[0,t]\times\mathbb{R}} p_s(y)^2 = \sqrt{t/\pi} < \infty$ in dimension $1$, the mild solution has a modification that is locally $\alpha$-Hölder in $t$ and $\beta$-Hölder in $x$ on $(0, \infty) \times \mathbb{R}$ for every $\alpha < 1/4$ and $\beta < 1/2$.

## Depends on

- [Space-time white noise](space-time-white-noise-and-walsh-integral.md)
- [The Walsh stochastic integral against space-time white noise](walsh-stochastic-integral.md)

## Proof depends on

- [Space-time white noise](space-time-white-noise-and-walsh-integral.md)
- [The Walsh stochastic integral against space-time white noise](walsh-stochastic-integral.md)

## Sources

- J. B. Walsh, *An introduction to stochastic partial differential equations*, in *École d'Été de Probabilités de Saint-Flour XIV—1984*, Lecture Notes in Math. 1180, Springer (1986), 265–439, [Springer](https://doi.org/10.1007/BFb0074920), Chapter 3, Theorem 3.2 (pp. 313–320).
- D. Khoshnevisan, *Analysis of Stochastic Partial Differential Equations*, CBMS Regional Conference Series in Mathematics 119, American Mathematical Society (2014), [AMS](https://doi.org/10.1090/cbms/119), Chapter 4, Theorem 4.2.1 and Chapter 5.
