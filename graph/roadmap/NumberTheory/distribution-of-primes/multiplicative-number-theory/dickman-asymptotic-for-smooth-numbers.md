# Dickman–de Bruijn–Hildebrand asymptotic for smooth numbers

For every $\varepsilon > 0$, uniformly in $y \ge 2$ and $1 \le u \le \exp((\log y)^{3/5 - \varepsilon})$ where $u = \log x / \log y$, the smooth-number count satisfies $\Psi(x, y) = x\rho(u)\bigl(1 + O_\varepsilon(\log(u + 1)/\log y)\bigr)$, where $\rho$ is the Dickman–de Bruijn function.

Let $\rho \colon \mathbb{R} \to \mathbb{R}$ be the unique [Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md) satisfying $\rho(u) = 1$ for $0 \le u \le 1$ and $u\rho'(u) = -\rho(u - 1)$ for $u > 1$. Then for every fixed $\varepsilon > 0$, there exists a constant $C_\varepsilon > 0$ such that uniformly for all real $x \ge y \ge 2$ with $u = \frac{\log x}{\log y}$ satisfying

$$
1 \le u \le \exp\!\left((\log y)^{3/5 - \varepsilon}\right),
$$

one has

$$
\Psi(x, y) = x\,\rho(u)\left(1 + O_\varepsilon\!\left(\frac{\log(u + 1)}{\log y}\right)\right).
$$

In particular, for every fixed real $u > 0$, $\lim_{x \to \infty} \frac{\Psi(x, x^{1/u})}{x} = \rho(u)$ (Dickman 1930).

## Depends on

- [Smooth-number counting function $\Psi(x, y)$](smooth-number-counting-function.md)
- [Dickman–de Bruijn functions](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md)

## Proof depends on

- [Smooth-number counting function $\Psi(x, y)$](smooth-number-counting-function.md)
- [Dickman–de Bruijn functions](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/is-dickman-de-bruijn.md)
- [Delay differential equation of the Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/delay-eq.md)
- [Existence and uniqueness of the Dickman–de Bruijn function](../../../Analysis/special-functions/elementary-transcendental-functions/dickman-de-bruijn-function/exists-unique-is-dickman-de-bruijn.md)
- [Vinogradov–Korobov zero-free region](../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/mean-value-of-2-n-over-squareful-numbers/zeta-ne-zero-vinogradov-korobov.md)

## Expansion

Break the proof into: (1) establishing Hildebrand's exact functional identity $\Psi(x, y)\log x = \int_1^x \frac{\Psi(t, y)}{t}\,dt + \sum_{\substack{p^m \le x \\ p \le y}} \Psi(x/p^m, y)\log p$ by double-counting $\sum_{n \le x,\, P^+(n) \le y} \log n$; (2) proving the fixed-$u$ Dickman limit $\Psi(x, x^{1/u}) \sim x\rho(u)$ by induction on $\lceil u \rceil$ using the Buchstab identity and the Prime Number Theorem; (3) verifying the Prime Number Theorem in short intervals $[y, y + y\exp(-(\log y)^{3/5 - \varepsilon/2})]$ via the Vinogradov–Korobov zero-free region to bootstrap the ratio $\Psi(x, y) / (x\rho(u))$ inductively in steps of size $\Delta u = 1$ (Hildebrand 1986, Lemmas 1–4); and (4) tracking the error propagation across $u \le \exp((\log y)^{3/5 - \varepsilon})$ to obtain the relative error $O_\varepsilon(\log(u + 1)/\log y)$.

## Sources

- K. Dickman, *On the frequency of numbers containing prime factors of a certain relative magnitude*, Ark. Mat. Astron. Fys. 22A (1930), no. 10, 1–14.
- A. Hildebrand, *On the number of positive integers $\le x$ and free of prime factors $> y$*, [J. Number Theory 22 (1986), no. 3, 289–307](https://doi.org/10.1016/0022-314X(86)90013-2), Theorem 1.
- G. Tenenbaum, [*Introduction to Analytic and Probabilistic Number Theory*](https://doi.org/10.1090/gsm/163), 3rd ed., AMS Graduate Studies in Mathematics 163 (2015), Chapter III.5, Theorem 5.13.
