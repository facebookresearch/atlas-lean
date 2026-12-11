# Levinson's theorem that at least one third of zeta zeros lie on the critical line

Levinson's mollifier method proves unconditionally that at least one third of the nontrivial zeros of the Riemann zeta function lie on the critical line $\operatorname{Re}(s) = \tfrac{1}{2}$.

For the Riemann zeta function,

$$
\liminf_{T \to \infty} \frac{N_0(T)}{N(T)} \ge \frac{1}{3},
$$

and in fact Levinson's original choice of linear mollifier polynomial achieves the strict lower bound $\liminf_{T \to \infty} N_0(T) / N(T) > 0.3474 > \tfrac{1}{3}$ (moreover, the same bound holds for simple zeros on the critical line, $N_0^*(T)$).

## Depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)

## Proof depends on

- [Zero-counting function of the Riemann zeta function](../../zeros-of-the-riemann-zeta-function/zeta-zero-count.md)
- [Critical-line zero-counting functions $N_0(T)$ and $N_0^*(T)$](critical-line-zero-count.md)
- [Riemann–von Mangoldt formula for $N(T)$](riemann-von-mangoldt-formula.md)
- [Functional equation of the Riemann xi function](../../riemann-xi-function/riemann-xi-one-sub.md)

## Expansion

Break the proof into: (1) writing the functional equation symmetrically as $\xi(s) = G(s) + G(1 - s)$ where $G(s) = \pi^{-s/2}\Gamma(s/2)\bigl(\zeta(s) + \frac{\zeta'(s)}{\log(T/2\pi)}\bigr)$ (or Levinson's auxiliary function $f(s) = \zeta(s) + \zeta'(s)/L$) so that zeros of $\zeta$ on $\operatorname{Re}(s) = \tfrac{1}{2}$ correspond to zeros of $\operatorname{Re}(G(\tfrac{1}{2} + it))$; (2) applying Littlewood's lemma to $\psi(s) G(s)$ on the rectangle $[a, 3] \times [T, T+U]$ with $a = \tfrac{1}{2} - R / L$ and a mollifier $\psi(s) = \sum_{n \le y} \mu(n) n^{-s} P\bigl(\frac{\log(y/n)}{\log y}\bigr)$ of length $y = T^{1/2}/(\log T)^{10}$; (3) bounding the mean square $\frac{1}{U}\int_T^{T+U} |\psi G(a + it)|^2\,dt$ asymptotically via shifted-divisor correlations and the convexity inequality $\frac{1}{U}\int \log|\psi G| \le \frac{1}{2}\log\bigl(\frac{1}{U}\int |\psi G|^2\bigr)$; and (4) optimizing $R$ and the mollifier polynomial $P$ to deduce $N_0(T) > 0.3474\,N(T)$.

## Sources

- N. Levinson, *More than one third of zeros of Riemann's zeta-function are on $\sigma = 1/2$*, [Adv. Math. 13 (1974), 383–436](https://doi.org/10.1016/0001-8708(74)90074-7).
- D. R. Heath-Brown, *Simple zeros of the Riemann zeta-function on the critical line*, [Bull. London Math. Soc. 11 (1979), 17–18](https://doi.org/10.1112/blms/11.1.17) (showing Levinson's method counts simple zeros $N_0^*(T)$).
