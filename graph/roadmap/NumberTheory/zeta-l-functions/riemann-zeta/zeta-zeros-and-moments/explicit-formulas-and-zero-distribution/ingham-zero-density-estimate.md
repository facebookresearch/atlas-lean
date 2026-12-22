# Ingham's zero-density estimate for the Riemann zeta function

The zero-density counting function of the Riemann zeta function satisfies Ingham's bound $N(\sigma, T) \ll T^{3(1 - \sigma)/(2 - \sigma)} (\log T)^6$ uniformly for $\tfrac{1}{2} \le \sigma \le 1$ and $T \ge 2$.

There exists an absolute constant $C > 0$ such that for every real $\sigma$ with $\tfrac{1}{2} \le \sigma \le 1$ and every real $T \ge 2$,

$$
N(\sigma, T) \le C\, T^{\frac{3(1 - \sigma)}{2 - \sigma}} (\log T)^6.
$$

## Depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)

## Proof depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)
- [Riemann–von Mangoldt formula for $N(T)$](riemann-von-mangoldt-formula.md)
- [Uniform fourth-moment bound for the Riemann zeta function](../../../../arithmetic-functions/special-integer-classes/powerful-and-power-free-numbers/mean-value-of-2-n-over-squareful-numbers/zeta-fourth-moment-le-uniform.md)

## Expansion

Break the proof into (following Vaughan, Chapter 28, Theorem 28.1, equation (28.9) at $q = 1$, where $N_1(\sigma, 1, T) = 2 N(\sigma, T)$ by conjugate symmetry): (1) constructing the truncated Möbius mollifier $M(s) = \sum_{n \le K} \mu(n) n^{-s}$ and the zero-detecting function $\zeta(s) M(s) - 1$; (2) separating zeros into large-value sets for Dirichlet polynomials and critical-line Mellin integrals; (3) bounding the frequency of large values via the mean-value theorem for Dirichlet polynomials and the fourth moment of $\zeta(\tfrac{1}{2} + it)$; and (4) optimizing the truncation length to obtain $N(\sigma, T) \ll T^{3(1 - \sigma)/(2 - \sigma)} (\log T)^6$ uniformly on $[\tfrac{1}{2}, 1]$.

## Sources

- A. E. Ingham, *On the estimation of $N(\sigma, T)$*, [Quart. J. Math. Oxford Ser. 11 (1940), 201–202](https://doi.org/10.1093/qmath/os-11.1.201).
- R. C. Vaughan, [*Math 597-05 Chapter 28: Zero Density Estimates*](https://personal.science.psu.edu/rcv4/597-5f25/Class597-28.pdf) (October 19, 2025), Theorem 28.1, equation (28.9) (at $q = 1$).
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Theorem 9.19(B), p. 237.
