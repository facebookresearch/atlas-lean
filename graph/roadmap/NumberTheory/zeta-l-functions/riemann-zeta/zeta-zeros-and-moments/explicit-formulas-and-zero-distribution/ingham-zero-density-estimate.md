# Ingham's zero-density estimate for the Riemann zeta function

The zero-density counting function of the Riemann zeta function satisfies Ingham's bound $N(\sigma, T) \ll T^{3(1 - \sigma)/(2 - \sigma)} (\log T)^5$ uniformly for $\tfrac{1}{2} \le \sigma \le 1$ and $T \ge 2$.

There exists an absolute constant $C > 0$ such that for every real $\sigma$ with $\tfrac{1}{2} \le \sigma \le 1$ and every real $T \ge 2$,

$$
N(\sigma, T) \le C\, T^{\frac{3(1 - \sigma)}{2 - \sigma}} (\log T)^5.
$$

Because $2 - \sigma \ge 1$ on $[\tfrac{1}{2}, 1]$, the exponent $\frac{3(1 - \sigma)}{2 - \sigma}$ is well-defined and finite throughout the interval, vanishes at $\sigma = 1$, equals $1$ at $\sigma = \tfrac{1}{2}$, and attains the uniform linear majorant $\frac{3(1 - \sigma)}{2 - \sigma} \le \frac{12}{5}(1 - \sigma)$ on $[\tfrac{1}{2}, \tfrac{3}{4}]$.

## Depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)

## Proof depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)
- [Riemann–von Mangoldt formula for $N(T)$](riemann-von-mangoldt-formula.md)
- [Uniform fourth-moment bound for the Riemann zeta function](../../../../arithmetic-functions/special-integer-classes/mean-value-of-2-n-over-squareful-numbers/zeta-fourth-moment-le-uniform.md)

## Expansion

Break the proof into: (1) constructing the truncated Möbius mollifier $M_X(s) = \sum_{n \le X} \mu(n) n^{-s}$ and the zero-detecting function $f_X(s) = \zeta(s) M_X(s) - 1$; (2) applying Littlewood's lemma on the rectangle $[\sigma_0, 2] \times [0, T]$ together with the convexity bound for $1 - f_X(s)^2$ to relate $\int_\sigma^1 N(u, T)\,du$ to mean-square integrals of $|f_X(s)|$; (3) bounding the mean square of $|\zeta(\sigma + it) M_X(\sigma + it)|$ via Hölder's inequality using the fourth moment of $\zeta(\tfrac{1}{2} + it)$ and the mean square of $|M_X(\sigma + it)|$; and (4) optimizing the parameter $X = T^{(2\sigma - 1)/(2 - \sigma)}$ (or the standard Dirichlet-polynomial zero-detector form in Iwaniec–Kowalski, Theorem 10.4).

## Sources

- A. E. Ingham, *On the estimation of $N(\sigma, T)$*, [Quart. J. Math. Oxford Ser. 11 (1940), 291–292](https://doi.org/10.1093/qmath/os-11.1.291).
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Theorem 9.19(B), p. 237.
- H. Iwaniec and E. Kowalski, [*Analytic Number Theory*](https://doi.org/10.1090/coll/053), AMS Colloquium Publications 53 (2004), Theorem 10.4, p. 262.
