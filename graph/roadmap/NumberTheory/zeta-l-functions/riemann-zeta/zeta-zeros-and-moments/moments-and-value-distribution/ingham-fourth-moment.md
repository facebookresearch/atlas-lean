# Ingham's asymptotic for the fourth moment of the Riemann zeta function

The fourth moment of the Riemann zeta function on the critical line satisfies Ingham's asymptotic $\int_0^T |\zeta(\tfrac{1}{2} + it)|^4\,dt = \frac{1}{2\pi^2} T (\log T)^4 + O(T (\log T)^3)$ as $T \to \infty$.

For every real $T \ge 2$, the fourth moment $I_2(T) = \int_0^T |\zeta(\tfrac{1}{2} + it)|^4\,dt$ satisfies

$$
\int_0^T \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^4 dt = \frac{1}{2\pi^2} T (\log T)^4 + O\!\left(T (\log T)^3\right),
$$

with an absolute implied constant. The leading coefficient $\frac{1}{2\pi^2}$ equals $f_{\mathrm{KS}}(2)\,a(2) = \frac{1}{12} \cdot \frac{6}{\pi^2}$ in the Keating–Snaith moment conjecture, and the asymptotic refines the uniform upper bound $\int_1^T |\zeta(\sigma + it)|^4\,dt \ll T(\log T)^4$.

## Depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)

## Proof depends on

- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)
- [Hardy–Littlewood–Ingham asymptotic for the second moment of zeta](hardy-littlewood-second-moment.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)

## Expansion

Break the proof into: (1) deriving the Hardy–Littlewood approximate functional equation for $\zeta(\tfrac{1}{2} + it)^2 = \sum_{n \le t/(2\pi)} d(n) n^{-1/2 - it} + \chi(\tfrac{1}{2} + it)^2 \sum_{n \le t/(2\pi)} d(n) n^{-1/2 + it} + O(\log t)$, where $d(n)$ is the divisor function; (2) evaluating the diagonal contribution $2 \sum_{n \le T/(2\pi)} \frac{d(n)^2}{n}(T - 2\pi n)$ via Ramanujan's identity $\sum_{n=1}^{\infty} d(n)^2 n^{-s} = \zeta(s)^4 / \zeta(2s)$ (which has a fourth-order pole at $s = 1$ with leading Laurent coefficient $1/\zeta(2) = 6/\pi^2$, yielding $\frac{1}{2\pi^2} T (\log T)^4 + O(T(\log T)^3)$); and (3) bounding the off-diagonal terms and cross-terms by the Montgomery–Vaughan Hilbert inequality (or Ingham's divisor-correlation estimate) to fit within $O(T(\log T)^3)$.

## Sources

- A. E. Ingham, *Mean-value theorems in the theory of the Riemann zeta-function*, [Proc. London Math. Soc. (2) 27 (1926), 273–300](https://doi.org/10.1112/plms/s2-27.1.273), Theorem B.
- E. C. Titchmarsh (revised by D. R. Heath-Brown), [*The Theory of the Riemann Zeta-Function*](https://global.oup.com/academic/product/the-theory-of-the-riemann-zeta-function-9780198533696), 2nd ed., Oxford University Press (1986), Theorem 7.6, p. 145.
