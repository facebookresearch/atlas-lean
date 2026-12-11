# Prime-number-theorem asymptotic for the cancellation factor $\Phi_n$

Let $m_0 > 0$, $m_3 \ge 1$, and let $\phi : \mathbb{R} \to \mathbb{Z}_{\ge 0}$ be a $1$-periodic, right-continuous step function with finitely many jump discontinuities in $[0, 1)$ that vanishes on $[0, \delta)$ for some $\delta > 0$. Then the arithmetic cancellation factor $\Phi_n = \prod_{\sqrt{m_0 n} < p \le m_3 n} p^{\phi(n/p)}$ satisfies

$$
\lim_{n \to \infty} \frac{\log \Phi_n}{n} = \int_0^1 \phi(x)\, d\psi(x) - \int_0^{1/m_3} \phi(x)\, \frac{dx}{x^2},
$$

where $\psi(x) = \Gamma'(x) / \Gamma(x)$ is the digamma function (so $d\psi(x) = \psi'(x)\,dx = \sum_{k=0}^{\infty} (x + k)^{-2}\,dx$).

The vanishing of $\phi$ on $[0, \delta)$ ensures convergence of both integrals near $x = 0$, and the subtracted term removes primes $p > m_3 n$ (corresponding to $k = 0$ and $x = n/p < 1/m_3$) that do not enter $\Phi_n$.

## Depends on

- [Arithmetic cancellation factor $\Phi_n$ via $p$-adic valuations](arithmetic-cancellation-factor-phi.md)
- [Logarithmic derivative of the real Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/deriv-log-gamma.md)

## Proof depends on

- [Arithmetic cancellation factor $\Phi_n$ via $p$-adic valuations](arithmetic-cancellation-factor-phi.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Logarithmic derivative of the real Gamma function](../../../../../Analysis/special-functions/gamma-function/digamma-and-trigamma-functions/deriv-log-gamma.md)

## Proof route

Write $\frac{1}{n} \log \Phi_n = \frac{1}{n} \sum_{k=0}^{\infty} \sum_{n/(k+1) < p \le n/k} \phi(n/p) \log p$ (restricted to $\sqrt{m_0 n} < p \le m_3 n$). On each interval $[\alpha, \beta) \subset [0, 1)$ where $\phi$ takes a constant integer value $v$, the contribution from the $k$-th block is $\frac{v}{n} \bigl(\vartheta(n/(k+\alpha)) - \vartheta(n/(k+\beta))\bigr)$, which by the prime number theorem $\vartheta(X) \sim X$ tends to $v \bigl(\frac{1}{k+\alpha} - \frac{1}{k+\beta}\bigr) = v \int_\alpha^\beta (x + k)^{-2}\,dx$. Summing over $k \ge 0$ (justified by uniform tail decay from $\vartheta(X) = O(X)$ and $p > \sqrt{m_0 n}$) yields $\int_0^1 \phi(x) \sum_{k=0}^{\infty} (x+k)^{-2}\,dx = \int_0^1 \phi(x)\,d\psi(x)$ minus the excluded $k = 0$, $x \in (0, 1/m_3)$ range $\int_0^{1/m_3} \phi(x)\,dx/x^2$.

## Sources

- W. Zudilin, [*Arithmetic of linear forms involving odd zeta values*](https://doi.org/10.5802/jtnb.447), *Journal de Théorie des Nombres de Bordeaux* 16 (2004), no. 1, pp. 251–291 ([arXiv:math/0206176v2](https://arxiv.org/abs/math/0206176v2)), Lemma 11.
- M. Hata, [*Rational approximations to $\pi$ and some other numbers*](https://doi.org/10.4064/aa-63-4-335-349), *Acta Arithmetica* 63 (1993), no. 4, pp. 335–349, §2.
- G. Rhin and C. Viola, [*The group structure for $\zeta(3)$*](https://doi.org/10.4064/aa97-3-6), *Acta Arithmetica* 97 (2001), no. 3, pp. 269–293, §5.
