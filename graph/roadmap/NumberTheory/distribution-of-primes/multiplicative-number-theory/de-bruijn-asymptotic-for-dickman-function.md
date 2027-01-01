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
- [Existence and uniqueness of the positive Dickman saddle point](dickman-positive-saddle-point.md)

## Proof depends on


- [Dickman–de Bruijn functions](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md)
- [Delay differential equation of the Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/delay-eq.md)
- [Existence and uniqueness of the Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/exists-unique-is-dickman-de-bruijn.md)
- [Entire Laplace transform of the Dickman function](dickman-entire-laplace-transform.md)

## Expansion

1. Derive the refined expansion $\xi(u)=L+\ell+\ell/L+O((\ell/L)^2)$ as $u\to\infty$, where $L=\log u$ and $\ell=\log L$ and all logarithms are natural.
2. Justify evaluating the inverse Laplace integral on the line $\operatorname{Re}(s)=-\xi(u)$, either directly by inversion on that line or by a justified contour shift. For a suitable cutoff $\delta>0$ that may depend on $u$, evaluate the local Gaussian contribution for $|\operatorname{Im}(s)|<\delta$, identify the prefactor in terms of $\xi'(u)$, and bound the complementary integral for $|\operatorname{Im}(s)|\ge\delta$ to obtain the relative $O(1/u)$ error.
3. Substitute the refined expansion into $-u\xi(u)+\int_0^{\xi(u)}(e^t-1)/t\,dt$, with the integrand extended by continuity at zero. Control the integral and the logarithm of the prefactor to obtain the elementary exponent $-u\bigl(L+\ell-1+(\ell-1)/L+O((\ell/L)^2)\bigr)$.

## Sources

- N. G. de Bruijn, *The asymptotic behaviour of a function occurring in the theory of primes*, J. Indian Math. Soc. (N.S.) 15 (1951), 25–32.
- A. Hildebrand and G. Tenenbaum, *Integers without large prime factors*, [J. Théor. Nombres Bordeaux 5 (1993), no. 2, 411–484](https://doi.org/10.5802/jtnb.101), Section 2, Corollary 2.3.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.5, Theorem 5.8.
