# De Bruijn's asymptotic for the Dickman function

As $u \to \infty$, the Dickman–de Bruijn function decays super-exponentially as $\rho(u) = \exp\bigl(-u(\log u + \log\log u - 1 + (\log\log u - 1)/\log u + O((\log\log u/\log u)^2))\bigr)$, so $\rho(u) = u^{-(1 + o(1))u}$.

Let $\rho \colon \mathbb{R} \to \mathbb{R}$ be the unique [Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md). Then as $u \to +\infty$ (for $u \ge 3$),

$$
\rho(u) = \exp\!\left(-u\left(\log u + \log\log u - 1 + \frac{\log\log u - 1}{\log u} + O\!\left(\left(\frac{\log\log u}{\log u}\right)^2\right)\right)\right).
$$

More precisely, letting $\xi = \xi(u) > 0$ be the unique positive solution of $e^\xi - 1 = u\xi$ (for $u > 1$), de Bruijn (1951) and Hildebrand–Tenenbaum (1993, Corollary 2.3) showed that

$$
\rho(u) = \bigl(1 + O(1/u)\bigr) \sqrt{\frac{\xi'(u)}{2\pi}} \exp\!\left(\gamma - u\xi + \int_0^\xi \frac{e^t - 1}{t}\,dt\right) \qquad (u \to +\infty),
$$

where $\gamma$ is the Euler–Mascheroni constant and $\xi'(u) = \frac{\xi}{u\xi - u + 1} > 0$.

## Depends on

- [Dickman–de Bruijn functions](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md)

## Proof depends on

- [Dickman–de Bruijn functions](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md)
- [Delay differential equation of the Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/delay-eq.md)
- [Existence and uniqueness of the Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/exists-unique-is-dickman-de-bruijn.md)

## Expansion

Break the proof into: (1) computing the Laplace transform of $\rho(u)$ from the delay differential equation $u\rho'(u) + \rho(u - 1) = 0$ as $\hat{\rho}(s) = \int_0^\infty \rho(u) e^{-su}\,du = \exp\bigl(\gamma + \int_0^s \frac{e^{-t} - 1}{t}\,dt\bigr)$ (valid as an entire function of $s \in \mathbb{C}$); (2) proving the existence, uniqueness, and asymptotic expansion $\xi(u) = \log u + \log\log u + \frac{\log\log u}{\log u} + O\bigl(\frac{(\log\log u)^2}{(\log u)^2}\bigr)$ of the saddle point $e^\xi - 1 = u\xi$ for $u > 1$; (3) shifting the Laplace inversion contour $\rho(u) = \frac{1}{2\pi i} \int_{c - i\infty}^{c + i\infty} \hat{\rho}(s) e^{su}\,ds$ to the vertical line $\operatorname{Re}(s) = -\xi(u)$ and evaluating the saddle-point Gaussian integral near $s = -\xi(u)$ while bounding the tail $| \operatorname{Im}(s) | \ge \delta$; and (4) substituting the asymptotic expansion of $\xi(u)$ into $\exp(-u\xi + \int_0^\xi \frac{e^t - 1}{t}\,dt)$ to obtain the explicit elementary form.

## Sources

- N. G. de Bruijn, *The asymptotic behaviour of a function occurring in the theory of primes*, J. Indian Math. Soc. (N.S.) 15 (1951), 25–32.
- A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, [J. Théor. Nombres Bordeaux 5 (1993), no. 2, 411–484](https://doi.org/10.5802/jtnb.101), Section 2, Corollary 2.3.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.5, Theorem 5.8.
