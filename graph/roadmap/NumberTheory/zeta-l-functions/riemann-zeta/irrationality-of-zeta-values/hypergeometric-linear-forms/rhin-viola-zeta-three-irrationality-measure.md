# Rhin–Viola irrationality measure for $\zeta(3)$

The irrationality exponent of $\zeta(3)$ satisfies the Rhin–Viola upper bound

$$
\mu(\zeta(3)) \le 5.51389062\dots < 5.513891.
$$

This bound arises from the order-$1920$ permutation group $\mathfrak{G}$ acting on the $10$-parameter Beukers–Hata–Nesterenko family along the integer direction $(\alpha_1, \alpha_2, \alpha_3, \alpha_4) = (18, 17, 16, 19)$ and $(\beta_1, \beta_2, \beta_3, \beta_4) = (0, 7, 31, 32)$, where $C_0 = 47.15472079\dots$, $C_1 = 48.46940964\dots$, and the $\Phi_n$-reduced denominator exponent $C_2 < C_0$ yield $\mu(\zeta(3)) \le (C_0 + C_1) / (C_0 - C_2)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/transcendence-irrationality/liouville-numbers-and-transcendental-approximati/irrationality-exponent.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/transcendence-irrationality/liouville-numbers-and-transcendental-approximati/irrationality-exponent.md)
- [Rhin–Viola permutation group for $\zeta(3)$ via Bailey's transformation](rhin-viola-zeta-three-permutation-group.md)
- [Prime-number-theorem asymptotic for the cancellation factor $\Phi_n$](arithmetic-cancellation-pnt-asymptotic.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Irrationality measure from exponential integer linear forms](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/irrationality-measure-from-exponential-forms.md)

## Expansion

Separate the quantitative steps of Rhin–Viola (2001, §5, Theorem 5.1) and Zudilin (2004, §5, Lemmas 10–12, Proposition 3, Theorem 1):

1. Denominator inclusion $D_{m_1 n}^2 D_{m_2 n} \Phi_n^{-1} H(\mathbf{c} n) \in 2\mathbb{Z}\zeta(3) + \mathbb{Z}$ from the $480$ coset representatives of $\mathfrak{G} / \mathfrak{G}_0$ (Zudilin 2004, §4 and Lemma 10).
2. Saddle-point asymptotics at the real zeros $\tau_0 = 8.44961969\dots < \tau_1 = 27.38620119\dots$ of $\prod_{j=1}^4(\tau - \alpha_j) - \prod_{k=1}^4(\tau - \beta_k)$, giving $\frac{1}{n}\log|H_n| \to -C_0$ and $\limsup \frac{1}{n}\log\max(|A_n|, |B_n|) \le C_1$ (Zudilin Lemma 12).
3. Certified evaluation of the floor-sum digamma integral over $\mathfrak{G} / \mathfrak{G}_0$ in $C_2 = 2m_1 + m_2 - \bigl(\int_0^1 \phi(x)\,d\psi(x) - \int_0^{1/m_3} \phi(x)\,dx/x^2\bigr)$ proving $C_0 > C_2$ and $(C_0 + C_1)/(C_0 - C_2) < 5.513891$.

## Sources

- G. Rhin and C. Viola, [*The group structure for $\zeta(3)$*](https://doi.org/10.4064/aa97-3-6), *Acta Arithmetica* 97 (2001), no. 3, pp. 269–293, Theorem 5.1.
- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §5, Lemmas 10–12, Proposition 3, and Theorem 1.
