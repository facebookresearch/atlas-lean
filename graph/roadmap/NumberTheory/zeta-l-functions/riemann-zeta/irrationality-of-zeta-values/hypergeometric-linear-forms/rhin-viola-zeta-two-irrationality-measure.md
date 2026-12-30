# Rhin–Viola irrationality measure for $\zeta(2)$

The irrationality exponent of $\zeta(2) = \pi^2 / 6$ satisfies the Rhin–Viola upper bound

$$
\mu(\zeta(2)) \le 5.44124250\dots < 5.441243.
$$

This bound is obtained from the order-$120$ permutation group $\mathfrak{G}$ acting on the $5$-parameter Beukers-type integral family along the integer direction $(\alpha_1, \alpha_2, \alpha_3) = (13, 12, 14)$ and $(\beta_1, \beta_2, \beta_3) = (0, 24, 28)$, where the saddle-point constants $C_0, C_1$ and the $\Phi_n$-reduced denominator exponent $C_2 < C_0$ yield $\mu(\zeta(2)) \le (C_0 + C_1) / (C_0 - C_2)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/irrationality-exponent/irrationality-exponent.md)

## Proof depends on


- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/irrationality-exponent/irrationality-exponent.md)
- [Rhin–Viola permutation group for $\zeta(2)$](rhin-viola-zeta-two-permutation-group.md)
- [Prime-number-theorem asymptotic for the cancellation factor $\Phi_n$](arithmetic-cancellation-pnt-asymptotic.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Irrationality measure from exponential integer linear forms](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/irrationality-measure-from-exponential-forms.md)
- [Arithmetic cancellation factor $\Phi_n$ via $p$-adic valuations](arithmetic-cancellation-factor-phi.md)
- [Cyclic denominator bound for the Rhin–Viola double integral](rhin-viola-cyclic-denominator.md)
- [A maximal denominator pair in the Rhin–Viola permutation orbit](rhin-viola-maximal-denominator-pair.md)
- [Large-prime divisibility from the Rhin–Viola factorial ratios](rhin-viola-large-prime-divisibility.md)

## Expansion

1. Establish the full inclusion $D_{m_1n}D_{m_2n}\Phi_n^{-1}H(\mathbf c n)\in\mathbb Z\zeta(2)+\mathbb Z$ in Zudilin's notation. Account for the 60 representatives of $\mathfrak G/\mathfrak G_0$, their 12 factorial products $\Pi(\mathbf c')$, and the prime-power divisibility, including the $p^2$ step, needed for the full reduction. The linked Rhin–Viola results supply the unreduced cyclic denominator bound, a coordinatewise maximal denominator pair across the orbit, and a first-power cancellation test in integral notation. See Zudilin (2004), §6, at the definition of the 60-element set $\mathcal M(\mathbf c)=\{q\mathbf c:q\in\mathfrak G/\mathfrak G_0\}$, and Rhin–Viola (1996), §4, Theorem 4.2 and pp. 47–51.
2. Establish the saddle-point asymptotics of $H(\mathbf c n)=A_n\zeta(2)-B_n$ and its coefficients. Relate the decay and growth rates to $C_0=-\operatorname{Re}f_0(\tau_0)$ and $C_1=\operatorname{Re}f_0(\tau_1)$, where $\tau_0<\tau_1$ are the real zeros of $(\tau-\alpha_1)(\tau-\alpha_2)(\tau-\alpha_3)-(\tau-\beta_1)(\tau-\beta_2)(\tau-\beta_3)$ for the direction in item 3. See Zudilin (2004), §6, immediately before Proposition 4, and Rhin–Viola (1996), §5.
3. Give certified interval bounds for $\int_0^1\phi(x)\,d\psi(x)-\int_0^{1/m_3}\phi(x)\,dx/x^2$ at $(\alpha_1,\alpha_2,\alpha_3)=(13,12,14)$ and $(\beta_1,\beta_2,\beta_3)=(0,24,28)$, sufficient together with bounds on the saddle-point constants to verify $C_0>C_2$ and $(C_0+C_1)/(C_0-C_2)<5.441243$. See Zudilin (2004), §6, Proposition 4 and Theorem 2, with direction (6.9).

## Sources

- G. Rhin and C. Viola, [*On a permutation group related to $\zeta(2)$*](https://doi.org/10.4064/aa-77-1-23-56), *Acta Arithmetica* 77 (1996), no. 1, pp. 23–56, Theorem 1.
- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §6, Proposition 4 and Theorem 2.
