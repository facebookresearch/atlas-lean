# Goldston–Montgomery equivalence between pair correlation and prime variance

Assuming the Riemann hypothesis, the strong pair-correlation asymptotic $F(\frac{\log X}{\log T}, T) \sim 1$ and the short-interval Chebyshev variance asymptotic $I(X, \delta) \sim \tfrac{1}{2}\delta X^2 \log(1/\delta)$ imply each other on matched parameter ranges.

Assume the Riemann hypothesis, let $\psi(x) = \sum_{n \le x} \Lambda(n)$, and consider the two asymptotics

$$
I(X, \delta) := \int_1^X \bigl(\psi((1 + \delta)x) - \psi(x) - \delta x\bigr)^2 dx \sim \frac{1}{2}\, \delta X^2 \log\!\left(\frac{1}{\delta}\right)
\qquad (X \to \infty)
$$

and

$$
F\!\left(\frac{\log X}{\log T},\, T\right) = 1 + o(1) \qquad (T \to \infty),
$$

where $F(\alpha, T)$ is Montgomery's form factor (equivalently, $\frac{T}{2\pi}(\log T)\,F(\frac{\log X}{\log T}, T) \sim \frac{T}{2\pi}\log T$, equations (9.1) and (9.2) of Goldston 2005). Then:

1. **Form factor to prime variance**: If $0 < B_1 \le B_2 \le 1$, then $I(X, \delta) \sim \tfrac{1}{2}\delta X^2 \log(1/\delta)$ holds uniformly for $X^{-B_2} \le \delta \le X^{-B_1}$ provided that $F(\frac{\log X}{\log T}, T) = 1 + o(1)$ holds uniformly for $X^{B_1}(\log X)^{-3} \le T \le X^{B_2}(\log X)^3$.

2. **Prime variance to form factor**: Conversely, if $1 \le A_1 \le A_2 < \infty$, then $F(\frac{\log X}{\log T}, T) = 1 + o(1)$ holds uniformly for $T^{A_1} \le X \le T^{A_2}$ provided that $I(X, \delta) \sim \tfrac{1}{2}\delta X^2 \log(1/\delta)$ holds uniformly for $X^{-1/A_1}(\log X)^{-3} \le \delta \le X^{-1/A_2}(\log X)^3$.

## Depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/von-mangoldt-function.md)

## Proof depends on

- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation form factor $F(\alpha, T)$](montgomery-form-factor.md)
- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/von-mangoldt-function.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](montgomery-pair-correlation-theorem.md)
- [Riemann–von Mangoldt explicit formula for the Chebyshev function](../explicit-formulas-and-zero-distribution/von-mangoldt-explicit-formula-psi.md)

## Expansion

Break the proof into (following Goldston 2005, Section 9, proof of Theorem 7; arXiv:math/0412313, pp. 19–22): (1) forming Montgomery's smoothed difference kernel $G_\kappa(t)$ with $e^\kappa = 1 + \delta = 1 + 1/T$ from Montgomery's explicit formula (3.11) under RH; (2) applying Parseval's identity $\int_{-\infty}^{\infty} |G_\kappa(t)|^2\,dt = \int_{-\infty}^{\infty} |\widehat{G_\kappa}(y)|^2\,dy$ to relate the weighted short-interval prime variance to a Fejér-weighted integral of the form factor $F(x, T)$ (equation (9.7)); and (3) executing the Tauberian transfer theorems in both directions between equations (9.1) and (9.2) on the matched exponent ranges $[B_1, B_2]$ and $[A_1, A_2]$ (Goldston–Montgomery 1987, Theorem 2).

## Sources

- D. A. Goldston, *Notes on pair correlation of zeros and prime numbers*, in *Recent Perspectives in Random Matrix Theory and Number Theory*, [LMS Lecture Note Series 322, Cambridge University Press (2005), 79–110](https://doi.org/10.1017/CBO9780511550492.005) ([arXiv:math/0412313](https://arxiv.org/abs/math/0412313)), Section 9, Theorem 7, equations (9.1)–(9.2).
- D. A. Goldston and H. L. Montgomery, *Pair correlation of zeros and primes in short intervals*, in *Analytic Number Theory and Diophantine Problems*, Progress in Mathematics 70, Birkhäuser (1987), pp. 183–203, Theorem 2.
