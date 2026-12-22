# Zudilin's saddle-point criterion for odd zeta values

Let $q \ge 7$ be odd, $r = 3$, and $\boldsymbol{\eta} = (\eta_0; \eta_1, \dots, \eta_q) \in \mathbb{Z}_{>0}^{q+1}$ satisfy $\eta_1 \le \dots \le \eta_q < \frac{1}{2} \eta_0$ and $\sum_{j=1}^{q} \eta_j \le \frac{q - 3}{2} \eta_0$. Let $\tau_0$ be a root with $\operatorname{Im} \tau_0 > 0$ and maximal $\operatorname{Re} \tau_0$ of

$$
(\tau - \eta_0)^3 \prod_{j=1}^{q} (\tau - \eta_j) - \tau^3 \prod_{j=1}^{q} (\tau - \eta_0 + \eta_j) = 0.
$$

For the scaled parameters $h_0 = \eta_0 n + 2$ and $h_j = \eta_j n + 1$ ($1 \le j \le q$), define on $\mathbb{C} \setminus \bigl((-\infty, \eta_0 - \eta_1] \cup [\eta_0, +\infty)\bigr)$ the auxiliary function

$$
f_0(\tau) = 3 \eta_0 \log(\eta_0 - \tau) + \sum_{j=1}^{q} \bigl(\eta_j \log(\tau - \eta_j) - (\eta_0 - \eta_j)\log(\tau - \eta_0 + \eta_j)\bigr) - 2 \sum_{j=1}^{3} \eta_j \log \eta_j + \sum_{j=4}^{q} (\eta_0 - 2\eta_j)\log(\eta_0 - 2\eta_j),
$$

and define the $1$-periodic integer-valued floor sum

$$
\phi_0(x, y) = \sum_{j=1}^{3} \bigl(\lfloor y \rfloor + \lfloor \eta_0 x - y \rfloor - \lfloor y - \eta_j x \rfloor - \lfloor (\eta_0 - \eta_j)x - y \rfloor - 2\lfloor \eta_j x \rfloor\bigr) + \sum_{j=4}^{q} \bigl(\lfloor (\eta_0 - 2\eta_j)x \rfloor - \lfloor y - \eta_j x \rfloor - \lfloor (\eta_0 - \eta_j)x - y \rfloor\bigr).
$$

Set $m_j = \max\{\eta_3, \eta_0 - 2\eta_4, \eta_0 - \eta_1 - \eta_{3+j}\}$ ($1 \le j \le q - 3$), $\phi(x) = \min_{0 \le y < 1} \phi_0(x, y)$, $C_0 = -\operatorname{Re} f_0(\tau_0)$, and $C_2 = 3 m_1 + m_2 + \dots + m_{q-3} - \bigl(\int_0^1 \phi(x)\,d\psi(x) - \int_0^{1/m_{q-3}} \phi(x)\,dx/x^2\bigr)$. If $\operatorname{Re} \tau_0 < \eta_0$, $\operatorname{Im} f_0(\tau_0) \notin \pi \mathbb{Z}$, and $C_0 > C_2$, then at least one of $\zeta(5), \zeta(7), \dots, \zeta(q - 2)$ is irrational.

At $q = 13$ with $\eta_0 = 91$, $\eta_1 = \eta_2 = \eta_3 = 27$, and $\eta_j = 25 + j$ ($4 \le j \le 13$), one has $C_0 = 227.58019641\dots > C_2 = 226.24944266\dots$ (the uncancelled denominator exponent $3 \cdot 35 + 34 + 8 \cdot 33 = 403$ is reduced by $\lim \frac{1}{n}\log\Phi_n = 176.750557\dots$), satisfying the criterion $C_0 > C_2$.

## Depends on


- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Zudilin's well-poised derivative linear forms in odd zeta values](zudilin-well-poised-derivative-forms.md)
- [Saddle phase for Zudilin’s derivative forms](zudilin-saddle-phase.md)
- [Floor minimum for Zudilin’s arithmetic cancellation](zudilin-cancellation-floor-minimum.md)

## Proof depends on


- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Zudilin's well-poised derivative linear forms in odd zeta values](zudilin-well-poised-derivative-forms.md)
- [Prime-number-theorem asymptotic for the cancellation factor $\Phi_n$](arithmetic-cancellation-pnt-asymptotic.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [First two cancellation levels for Zudilin’s four-value parameters](zudilin-first-cancellation-levels.md)

## Expansion

1. Derive the contour representation of $F(\mathbf h)$ with kernel $(\pi/\sin(\pi s))^3$. Evaluate the residues at integers $k\ge 1-h_1$ and justify the reduction to the real part of a Mellin–Barnes integral.
2. Justify the contour deformation and steepest-descent estimate at $\tau_0$ in Lemma 20. Prove that $\limsup_{n\to\infty}n^{-1}\log|F(\mathbf h)|=\operatorname{Re}f_0(\tau_0)$, with nonvanishing along a subsequence when $\operatorname{Im}f_0(\tau_0)\notin\pi\mathbb Z$.
3. For the stated $q=13$ parameters, certify that the upper-half-plane root of maximal real part is the one near $87.47900541+i\,3.32820690$, verify the saddle hypotheses, and certify $C_0>227.58$. Use the common first two cancellation levels to complete and verify the remaining regions $\Omega_3,\ldots,\Omega_9$, including their endpoints, and bound the integrals to certify $C_2<226.25<C_0$.

## Sources

- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §8, Lemma 20, Proposition 5, and Theorem 3.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), §3.3.
