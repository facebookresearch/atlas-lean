# Soundararajan's conditional upper bound for moments of zeta

Assuming the Riemann hypothesis, the $2k$-th moment of the Riemann zeta function on the critical line satisfies $\int_0^T |\zeta(\tfrac{1}{2} + it)|^{2k}\,dt \ll_{k,\varepsilon} T (\log T)^{k^2 + \varepsilon}$ for every real $k > 0$ and $\varepsilon > 0$.

Assume the Riemann hypothesis. Then for every real number $k > 0$ and every real $\varepsilon > 0$, there exists a constant $C_{k, \varepsilon} > 0$ such that for all real $T \ge 2$,

$$
\int_0^T \left|\zeta\!\left(\frac{1}{2} + it\right)\right|^{2k} dt \le C_{k, \varepsilon}\, T (\log T)^{k^2 + \varepsilon}.
$$

This establishes the conjectured order $T (\log T)^{k^2}$ up to an arbitrarily small power of $\log T$ for every positive real exponent $k$, improving Littlewood's classical RH bound $\exp\bigl(O(\log T / \log\log T)\bigr)$.

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Moments of the Riemann zeta function on the critical line](critical-line-zeta-moments.md)
- [Riemann–von Mangoldt formula for $N(T)$](../explicit-formulas-and-zero-distribution/riemann-von-mangoldt-formula.md)
- [Weil explicit formula for the zeta zero configuration](../../zeros-of-the-riemann-zeta-function/weil-explicit-formula-for-zeta.md)

## Expansion

Break the proof into: (1) proving Soundararajan's main proposition (2009, Main Proposition) under RH, bounding $\log|\zeta(\tfrac{1}{2} + it)| \le \operatorname{Re}\sum_{n \le x} \frac{\Lambda(n)}{n^{1/2 + \lambda_0/\log x + it}\log n}\frac{\log(x/n)}{\log x} + \frac{1 + \lambda_0}{2}\frac{\log t}{\log x} + O\bigl(\frac{1}{\log x}\bigr)$ for $2 \le x \le t^2$ via an explicit-formula identity for $\operatorname{Re}(-\zeta'/\zeta)$ and the positivity of the zero-sum contribution on RH; (2) estimating the frequency $\operatorname{meas}\{t \in [T, 2T] : \log|\zeta(\tfrac{1}{2} + it)| \ge V\}$ across large-deviation ranges $V \in [\sqrt{\log\log T},\, \frac{\log T}{\log\log T}]$ by splitting the prime sum at an intermediate cutoff $z$ and bounding high even moments of Dirichlet polynomials $\sum_{p \le z} c_p p^{-it}$ via orthogonality; and (3) integrating $2k \int_{-\infty}^{\infty} e^{2k V} \operatorname{meas}\{t : \log|\zeta(\tfrac{1}{2} + it)| \ge V\}\,dV$ to deduce $I_k(T) \ll_{k,\varepsilon} T (\log T)^{k^2 + \varepsilon}$.

## Sources

- K. Soundararajan, *Moments of the Riemann zeta function*, [Ann. of Math. (2) 170 (2009), no. 2, 981–993](https://doi.org/10.4007/annals.2009.170.981), Corollary A, p. 982.
