# Hardy–Littlewood asymptotic for the second moment of zeta

The second moment of the Riemann zeta function on the critical line satisfies Hardy and Littlewood's asymptotic $\int_0^T |\zeta(\tfrac{1}{2} + it)|^2\,dt \sim T \log T$ as $T \to \infty$.

As $T \to \infty$, the second moment $I_1(T) = \int_0^T |\zeta(\tfrac{1}{2} + it)|^2\,dt$ satisfies

$$
\lim_{T \to \infty} \frac{1}{T \log T} \int_0^T \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^2 dt = 1.
$$

## Depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)

## Proof depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)
- [Perron bound](../../../dirichlet-l-functions/perron-s-formula/perron-bound.md)

## Expansion

Break the proof into: (1) proving the approximate functional equation for $\zeta(\tfrac{1}{2} + it)$ representing $\zeta(\tfrac{1}{2} + it)$ as $\sum_{n \le \sqrt{t/(2\pi)}} n^{-1/2 - it} + \chi(\tfrac{1}{2} + it)\sum_{n \le \sqrt{t/(2\pi)}} n^{-1/2 + it} + O(t^{-1/4})$; (2) squaring and integrating termwise over $[T_0, T]$, isolating the diagonal sum $2 \sum_{n \le \sqrt{T/(2\pi)}} \frac{T - 2\pi n^2}{n} \sim T \log T$; and (3) bounding the off-diagonal oscillatory integrals $\int n^{-1/2 - it} m^{-1/2 + it}\,dt$ for $m \ne n$ and the cross-term integral involving $\chi(\tfrac{1}{2} + it)$ to show they are $o(T \log T)$.

## Sources

- G. H. Hardy and J. E. Littlewood, *Contributions to the theory of the Riemann zeta-function and the theory of the distribution of primes*, [Acta Math. 41 (1918), 119–196](https://doi.org/10.1007/BF02422942), Theorem 2.41.
- J. P. Keating and N. C. Snaith, *Random matrix theory and $\zeta(1/2 + it)$*, [Comm. Math. Phys. 214 (2000), 57–89](https://doi.org/10.1007/s002200000261), p. 59 (equations (4)–(5), $k = 1$).
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Chapter 7, Section 7.4, pp. 142–144.
