# Rhin–Viola irrationality measure for $\zeta(3)$

The irrationality exponent of $\zeta(3)$ satisfies the Rhin–Viola upper bound

$$
\mu(\zeta(3)) \le 5.51389062\dots < 5.513891.
$$

This bound arises from the order-$1920$ permutation group $\mathfrak{G}$ acting on the $10$-parameter Beukers–Hata–Nesterenko family along the integer direction $(\alpha_1, \alpha_2, \alpha_3, \alpha_4) = (18, 17, 16, 19)$ and $(\beta_1, \beta_2, \beta_3, \beta_4) = (0, 7, 31, 32)$, where $C_0 = 47.15472079\dots$, $C_1 = 48.46940964\dots$, and the $\Phi_n$-reduced denominator exponent $C_2 < C_0$ yield $\mu(\zeta(3)) \le (C_0 + C_1) / (C_0 - C_2)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/irrationality-exponent/irrationality-exponent.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Irrationality Exponent](../../../../diophantine-approximation/irrationality-exponent/irrationality-exponent.md)
- [Rhin–Viola permutation group for $\zeta(3)$ via Bailey's transformation](rhin-viola-zeta-three-permutation-group.md)
- [Prime-number-theorem asymptotic for the cancellation factor $\Phi_n$](arithmetic-cancellation-pnt-asymptotic.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Irrationality measure from exponential integer linear forms](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/irrationality-measure-from-exponential-forms.md)
- [Denominator inclusion with $\Phi_n$ cancellation for $\zeta(3)$ linear forms](denominator-inclusion-phi-cancellation-zeta-three.md)
- [Prime number](../../../../primes-primality/prime-number.md)
- [Logarithmic derivative of the real Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/deriv-log-gamma.md)

## Expansion

- Prove that $\frac{1}{n}\log|H_n| \to -C_0$ for $H_n = 2A_n\zeta(3)-B_n$ with $C_0 = 47.15472079\dots$ at $(\alpha_1,\alpha_2,\alpha_3,\alpha_4) = (18,17,16,19)$ and $(\beta_1,\beta_2,\beta_3,\beta_4) = (0,7,31,32)$ (stated without proof in Zudilin, 2004, Section 5, Lemma 12, pp. 268–269, and proof of Theorem 1, p. 269).
- Prove that $\limsup \frac{1}{n}\log\max(|A_n|, |B_n|) \le C_1$ for $H_n = 2A_n\zeta(3)-B_n$ with $C_1 = 48.46940964\dots$ at $(\alpha_1,\alpha_2,\alpha_3,\alpha_4) = (18,17,16,19)$ and $(\beta_1,\beta_2,\beta_3,\beta_4) = (0,7,31,32)$ (stated without proof in Zudilin, 2004, Section 5, Lemma 12, pp. 268–269, and proof of Theorem 1, p. 269).
- Define, for real $x$, $\phi(x) = \max_{\mathbf{c}'\in\mathcal{M}}\bigl(\lfloor c_{21}x\rfloor + \lfloor c_{31}x\rfloor + \lfloor c_{41}x\rfloor + \lfloor c_{12}x\rfloor + \lfloor c_{32}x\rfloor + \lfloor c_{42}x\rfloor + \lfloor c_{33}x\rfloor + \lfloor c_{44}x\rfloor - \lfloor c'_{21}x\rfloor - \lfloor c'_{31}x\rfloor - \lfloor c'_{41}x\rfloor - \lfloor c'_{12}x\rfloor - \lfloor c'_{32}x\rfloor - \lfloor c'_{42}x\rfloor - \lfloor c'_{33}x\rfloor - \lfloor c'_{44}x\rfloor\bigr)$, where $\mathbf{c} = (c_{jk})$ with $c_{jk} = |\alpha_j-\beta_k|$ is the direction matrix, $\mathcal{M}$ is its set of $480$ images in the [denominator inclusion for $\zeta(3)$ linear forms](denominator-inclusion-phi-cancellation-zeta-three.md), and $\lfloor\cdot\rfloor$ is the integral part (Zudilin, 2004, Section 5, before Lemma 11, p. 267).
- Prove that $\nu_p = \phi(n/p)$ for every [prime](../../../../primes-primality/prime-number.md) $p > \sqrt{m_0n}$ (Zudilin, 2004, Section 5, before Lemma 11, p. 267).
- Prove that $\phi$ takes only non-negative integer values (stated without proof in Zudilin, 2004, Section 5, before Lemma 11, p. 268).
- Prove that $\phi$ is $1$-periodic (Zudilin, 2004, Section 5, before Lemma 11, p. 268).
- Find a source for the step that $\phi$ is right-continuous.
- Find a source for the step that $\phi$ has finitely many jumps in $[0, 1)$.
- Find a source for the step that $\phi$ vanishes on $[0, 1/m_0)$.
- Prove that at $(\alpha_1,\alpha_2,\alpha_3,\alpha_4) = (18,17,16,19)$ and $(\beta_1,\beta_2,\beta_3,\beta_4) = (0,7,31,32)$, where $m_1 = m_3 = 16$ and $m_2 = 18$, the number $C_2 = 2m_1 + m_2 - \bigl(\int_0^1\phi(x)\,d\psi(x) - \int_0^{1/m_3}\phi(x)\,\frac{dx}{x^2}\bigr)$, where $\psi$ is the [logarithmic derivative of the gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/deriv-log-gamma.md), equals $2\cdot16+18-(24.18768530\dots-4) = 29.81231469\dots$, so that $C_0 > C_2$ and $(C_0+C_1)/(C_0-C_2) = 5.51389062\dots$ (stated without proof in Zudilin, 2004, Section 5, proof of Theorem 1, pp. 269–270).

## Sources

- G. Rhin and C. Viola, [*The group structure for $\zeta(3)$*](https://doi.org/10.4064/aa97-3-6), *Acta Arithmetica* 97 (2001), no. 3, pp. 269–293, Theorem 5.1.
- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), §5, Lemmas 10–12, Proposition 3, and Theorem 1.
- Version read for the located steps: the journal's PDF of W. Zudilin, *Arithmetic of linear forms involving odd zeta values*, *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291, <https://jtnb.centre-mersenne.org/item/10.5802/jtnb.447.pdf> (41 pages, fetched 18 December 2026), SHA-256 361855a1caae1a7d29e5fb83efacad6bb6a241c7dd9ebafbdbb77ab8891312c4; step locators give its page numbers.
