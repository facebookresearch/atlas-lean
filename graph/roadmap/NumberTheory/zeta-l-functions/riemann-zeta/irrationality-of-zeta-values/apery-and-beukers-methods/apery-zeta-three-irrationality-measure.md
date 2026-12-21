# Apéry's irrationality measure for $\zeta(3)$ and worked $n = 0, 1, 2$ verification

The irrationality exponent of $\zeta(3)$ satisfies Apéry's effective upper bound

$$
\mu(\zeta(3)) \le 1 + \frac{4 \log(1 + \sqrt{2}) + 3}{4 \log(1 + \sqrt{2}) - 3} = 13.417820\dots < 13.4179.
$$

Here $\log$ is the natural logarithm, $4 \log(1 + \sqrt{2}) = \log(17 + 12\sqrt{2}) \approx 3.525494 > 3$, and the bound is achieved by the cleared integer linear forms $2 d_n^3 (b_n \zeta(3) - a_n)$, where $d_n = \operatorname{lcm}\{1, \dots, n\}$.

## Worked verification for $n = 0, 1, 2$

Direct evaluation of $b_n = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2$ gives $b_0 = 1$, $b_1 = 1 + 4 = 5$, and $b_2 = 1 + 36 + 36 = 73$. At $n = 1$, Apéry's recurrence $(n+1)^3 u_{n+1} - (34n^3 + 51n^2 + 27n + 5) u_n + n^3 u_{n-1} = 0$ evaluates to

$$
2^3 \cdot 73 - (34 + 51 + 27 + 5) \cdot 5 + 1^3 \cdot 1 = 584 - 585 + 1 = 0.
$$

For the companion sequence $a_n = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2 \bigl(\sum_{m=1}^{n} m^{-3} + \sum_{m=1}^{k} (-1)^{m-1} / (2 m^3 \binom{n}{m}\binom{n+m}{m})\bigr)$, direct evaluation yields $a_0 = 0$, $a_1 = 6$, and $a_2 = 351/4$ (checking $2^3 \cdot (351/4) - 117 \cdot 6 + 1^3 \cdot 0 = 702 - 702 = 0$). With $d_2 = \operatorname{lcm}(1, 2) = 2$, the cleared integer is $2 d_2^3 a_2 = 2 \cdot 8 \cdot (351/4) = 1404 \in \mathbb{Z}$. Asymptotically, $(1 + \sqrt{2})^4 = 17 + 12\sqrt{2} \approx 33.9706 > e^3 \approx 20.0855$, so $2 d_n^3 |b_n \zeta(3) - a_n|$ decays exponentially at base $e^3 / (1 + \sqrt{2})^4 \approx 0.59126 < 1$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/irrationality-exponent/irrationality-exponent.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/irrationality-exponent/irrationality-exponent.md)
- [Exact Poincaré–Perron growth of Apéry's $\zeta(3)$ sequences](apery-zeta-three-asymptotic-growth.md)
- [A integral](../../../../diophantine-approximation/transcendence-irrationality/integrality/a-integral.md)
- [B integral](../../../../diophantine-approximation/transcendence-irrationality/integrality/b-integral.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Irrationality measure from exponential integer linear forms](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/irrationality-measure-from-exponential-forms.md)

## Proof route

Set $q_n = 2 d_n^3 b_n \in \mathbb{Z}$ and $p_n = 2 d_n^3 a_n \in \mathbb{Z}$ (using the denominator bounds [A integral](../../../../diophantine-approximation/transcendence-irrationality/integrality/a-integral.md) and [B integral](../../../../diophantine-approximation/transcendence-irrationality/integrality/b-integral.md), noting that the symbols `a` and `b` denote $b_n$ and $a_n$ there). By the prime-number-theorem asymptotic $d_n^{1/n} \to e$ and the exact Poincaré–Perron growth limits $b_n^{1/n} \to (1 + \sqrt{2})^4$ and $(b_n \zeta(3) - a_n)^{1/n} \to (\sqrt{2} - 1)^4$, one obtains $\frac{1}{n} \log q_n \to 4 \log(1 + \sqrt{2}) + 3 = \sigma$ and $\frac{1}{n} \log |q_n \zeta(3) - p_n| \to -(4 \log(1 + \sqrt{2}) - 3) = -\tau < 0$. Applying the exponential irrationality-measure criterion yields $\mu(\zeta(3)) \le 1 + \sigma / \tau = 1 + \frac{4 \log(1 + \sqrt{2}) + 3}{4 \log(1 + \sqrt{2}) - 3}$.

## Sources

- R. Apéry, [*Irrationalité de $\zeta(2)$ et $\zeta(3)$*](https://www.numdam.org/item/AST_1979__61__11_0/), *Astérisque* 61 (1979), pp. 11–13.
- A. van der Poorten, [*A proof that Euler missed … Apéry's proof of the irrationality of $\zeta(3)$*](https://doi.org/10.1007/BF03028234), *The Mathematical Intelligencer* 1 (1979), no. 4, pp. 195–203, §4–§5.
- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, p. 272.
