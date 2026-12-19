# Apéry's irrationality theorem and irrationality measure for $\zeta(2)$

Let $\varphi = (1 + \sqrt{5})/2$ be the golden ratio. Apéry's $\zeta(2)$ sequences satisfy

$$
\lim_{n \to \infty} \bigl(b_n^{(2)}\bigr)^{1/n} = \varphi^5 = \frac{11 + 5\sqrt{5}}{2} \approx 11.0902 > e^2 \approx 7.3891
$$

and $\lim_{n \to \infty} |b_n^{(2)} \zeta(2) - a_n^{(2)}|^{1/n} = \varphi^{-5}$. Consequently, $\zeta(2) = \pi^2 / 6$ is irrational, and its irrationality exponent satisfies

$$
\mu(\zeta(2)) \le 1 + \frac{5 \log \varphi + 2}{5 \log \varphi - 2} = 11.850782\dots < 11.8508.
$$

The bound uses the cleared integer linear forms $q_n = d_n^2 b_n^{(2)}$ and $p_n = d_n^2 a_n^{(2)}$, whose growth and error exponents are $\sigma = 5 \log \varphi + 2$ and $\tau = 5 \log \varphi - 2 > 0$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)
- [Irrationality Exponent](../../../../diophantine-approximation/transcendence-irrationality/liouville-numbers-and-transcendental-approximati/irrationality-exponent.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/transcendence-irrationality/liouville-numbers-and-transcendental-approximati/irrationality-exponent.md)
- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)
- [Apéry's recurrence, Casoratian, and denominator bound for $\zeta(2)$](apery-zeta-two-recurrence-and-denominators.md)
- [Poincaré–Perron theorem for linear recurrences](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/poincare-perron-recurrence-asymptotics.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Irrationality measure from exponential integer linear forms](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/irrationality-measure-from-exponential-forms.md)

## Proof route

Dividing Apéry's $\zeta(2)$ recurrence by $(n+1)^2$ yields limiting characteristic polynomial $\lambda^2 - 11\lambda - 1 = 0$, whose roots $\varphi^5 = (11 + 5\sqrt{5})/2$ and $-\varphi^{-5} = (11 - 5\sqrt{5})/2$ have distinct positive moduli. Since $b_n^{(2)} \ge 1$ is strictly increasing, Poincaré–Perron forces $b_{n+1}^{(2)}/b_n^{(2)} \to \varphi^5$, hence $(b_n^{(2)})^{1/n} \to \varphi^5$. From the alternating Casoratian series, $\zeta(2) - a_n^{(2)}/b_n^{(2)} = \sum_{k=n}^{\infty} 5(-1)^k / ((k+1)^2 b_k^{(2)} b_{k+1}^{(2)})$, whose leading term dominates and yields $|b_n^{(2)}\zeta(2) - a_n^{(2)}|^{1/n} \to \varphi^{-5}$. By the prime-number-theorem bound $d_n = e^{(1+o(1))n}$, the integer forms $q_n \zeta(2) - p_n = d_n^2 (b_n^{(2)} \zeta(2) - a_n^{(2)})$ satisfy $q_n^{1/n} \to e^2 \varphi^5$ and $|q_n \zeta(2) - p_n|^{1/n} \to e^2 \varphi^{-5} < 1$. Applying the exponential irrationality-measure criterion with $\sigma = 5\log\varphi + 2$ and $\tau = 5\log\varphi - 2$ gives $\mu(\zeta(2)) \le 1 + (5\log\varphi + 2)/(5\log\varphi - 2)$.

## Sources

- R. Apéry, [*Irrationalité de $\zeta(2)$ et $\zeta(3)$*](https://www.numdam.org/item/AST_1979__61__11_0/), *Astérisque* 61 (1979), pp. 11–13, p. 11.
- A. van der Poorten, [*A proof that Euler missed … Apéry's proof of the irrationality of $\zeta(3)$*](https://doi.org/10.1007/BF03028234), *The Mathematical Intelligencer* 1 (1979), no. 4, pp. 195–203, §9.
