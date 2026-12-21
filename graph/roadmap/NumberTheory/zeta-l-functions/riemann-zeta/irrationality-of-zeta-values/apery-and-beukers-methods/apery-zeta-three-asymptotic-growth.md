# Exact Poincaré–Perron growth of Apéry's $\zeta(3)$ sequences

Let $(a_n)_{n \ge 0}$ and $(b_n)_{n \ge 0}$ be Apéry's sequences for $\zeta(3)$, where $b_n = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}^2$ is the integer denominator sequence (denoted `a` in [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)) and $a_n$ is the rational companion sequence (denoted `b` in [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)). Then

$$
\lim_{n \to \infty} b_n^{1/n} = (1 + \sqrt{2})^4 = 17 + 12\sqrt{2} \approx 33.9706
$$

and the approximation error satisfies

$$
\lim_{n \to \infty} \bigl(b_n \zeta(3) - a_n\bigr)^{1/n} = (\sqrt{2} - 1)^4 = 17 - 12\sqrt{2} \approx 0.029437.
$$

In particular, $(1 + \sqrt{2})^4 > e^3 \approx 20.0855$, so the denominator-adjusted linear form decays exponentially at base $e^3 / (1 + \sqrt{2})^4 \approx 0.59126 < 1$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)
- [A recurrence](../../../../diophantine-approximation/transcendence-irrationality/recurrence/a-recurrence.md)
- [Casoratian](../../../../diophantine-approximation/transcendence-irrationality/approximation/casoratian.md)
- [Tendsto b div a](../../../../diophantine-approximation/transcendence-irrationality/approximation/tendsto-b-div-a.md)
- [Poincaré–Perron theorem for linear recurrences](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/poincare-perron-recurrence-asymptotics.md)

## Proof route

Dividing Apéry's three-term recurrence $(n+1)^3 u_{n+1} - (34n^3 + 51n^2 + 27n + 5)u_n + n^3 u_{n-1} = 0$ by $(n+1)^3$ produces the limiting characteristic equation $\lambda^2 - 34\lambda + 1 = 0$, whose roots $(1 + \sqrt{2})^4 = 17 + 12\sqrt{2}$ and $(\sqrt{2} - 1)^4 = 17 - 12\sqrt{2}$ are real, positive, and reciprocal. Because $b_n \ge 1$ is strictly increasing, the Poincaré–Perron theorem gives $b_{n+1}/b_n \to (1 + \sqrt{2})^4$, hence $b_n^{1/n} \to (1 + \sqrt{2})^4$. From the positive Casoratian $b_n a_{n+1} - b_{n+1} a_n = 6 / (n+1)^3$ and $a_n/b_n \to \zeta(3)$, telescoping yields $b_n \zeta(3) - a_n = 6 b_n \sum_{k=n}^{\infty} \frac{1}{(k+1)^3 b_k b_{k+1}}$, whose $k = n$ term satisfies $\frac{6}{(n+1)^3 b_{n+1}} \le b_n \zeta(3) - a_n \le \frac{C}{(n+1)^3 b_{n+1}}$; taking $n$-th roots gives $(b_n \zeta(3) - a_n)^{1/n} \to (1 + \sqrt{2})^{-4} = (\sqrt{2} - 1)^4$.

## Sources

- R. Apéry, [*Irrationalité de $\zeta(2)$ et $\zeta(3)$*](https://www.numdam.org/item/AST_1979__61__11_0/), *Astérisque* 61 (1979), pp. 11–13, pp. 12–13.
- A. van der Poorten, [*A proof that Euler missed … Apéry's proof of the irrationality of $\zeta(3)$*](https://doi.org/10.1007/BF03028234), *The Mathematical Intelligencer* 1 (1979), no. 4, pp. 195–203, §4–§5.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), §1.1.
