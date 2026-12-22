# Ingham's asymptotic for the fourth moment of the Riemann zeta function

The fourth moment of the Riemann zeta function on the critical line satisfies Ingham's asymptotic $\int_0^T |\zeta(\tfrac{1}{2} + it)|^4\,dt \sim \frac{1}{2\pi^2} T (\log T)^4$ as $T \to \infty$.

As $T \to \infty$, the fourth moment $I_2(T) = \int_0^T |\zeta(\tfrac{1}{2} + it)|^4\,dt$ satisfies

$$
\lim_{T \to \infty} \frac{1}{T (\log T)^4} \int_0^T \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^4 dt = \frac{1}{2\pi^2}.
$$

## Depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)

## Proof depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)
- [Hardy–Littlewood asymptotic for the second moment of zeta](hardy-littlewood-second-moment.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)

## Expansion

Break the proof into: (1) deriving the Hardy–Littlewood approximate functional equation for $\zeta(\tfrac{1}{2} + it)^2 = \sum_{n \le t/(2\pi)} d(n) n^{-1/2 - it} + \chi(\tfrac{1}{2} + it)^2 \sum_{n \le t/(2\pi)} d(n) n^{-1/2 + it} + O(\log t)$, where $d(n)$ is the divisor function; (2) evaluating the diagonal contribution $2 \sum_{n \le T/(2\pi)} \frac{d(n)^2}{n}(T - 2\pi n)$ via Ramanujan's identity $\sum_{n=1}^{\infty} d(n)^2 n^{-s} = \zeta(s)^4 / \zeta(2s)$, whose fourth-order pole at $s = 1$ with leading Laurent coefficient $1/\zeta(2)$ gives the asymptotic main term; and (3) bounding the off-diagonal terms and cross-terms to show they are $o(T(\log T)^4)$.

## Sources

- A. E. Ingham, *Mean-value theorems in the theory of the Riemann zeta-function*, [Proc. London Math. Soc. (2) 27 (1926), 273–300](https://doi.org/10.1112/plms/s2-27.1.273), Theorem B.
- J. P. Keating and N. C. Snaith, *Random matrix theory and $\zeta(1/2 + it)$*, [Comm. Math. Phys. 214 (2000), 57–89](https://doi.org/10.1007/s002200000261), p. 59 (equations (4)–(5), $k = 2$).
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Theorem 7.6, p. 145.
