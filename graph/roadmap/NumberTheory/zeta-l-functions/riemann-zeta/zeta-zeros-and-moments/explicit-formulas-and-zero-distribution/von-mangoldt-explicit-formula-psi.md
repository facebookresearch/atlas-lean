# Riemann–von Mangoldt explicit formula for the Chebyshev function

For every real $x > 1$, the normalized Chebyshev summatory function $\psi_0(x)$ equals $x - \sum_{\rho} x^\rho / \rho - \log(2\pi) - \tfrac{1}{2}\log(1 - x^{-2})$, where the zero sum is taken symmetrically over $|\operatorname{Im} \rho| \le T$ as $T \to \infty$.

Let $\Lambda$ be the von Mangoldt function, let $\psi(x) = \sum_{1 \le n \le x} \Lambda(n)$ for $x > 0$, and define its jump-normalized value for $x > 1$ by

$$
\psi_0(x) := \frac{1}{2}\lim_{\varepsilon \downarrow 0}\bigl(\psi(x + \varepsilon) + \psi(x - \varepsilon)\bigr) = \sum_{n \le x}{}^{\prime} \Lambda(n),
$$

where the prime indicates that the term $n = x$ is weighted by $\tfrac{1}{2}$ when $x \in \mathbb{Z}_{\ge 2}$. Then for every real $x > 1$,

$$
\psi_0(x) = x - \lim_{T \to \infty} \sum_{\substack{\rho \\ |\operatorname{Im} \rho| \le T}} \frac{x^\rho}{\rho} - \log(2\pi) - \frac{1}{2}\log\!\left(1 - x^{-2}\right),
$$

where $\rho$ runs over the nontrivial zeros of $\zeta(s)$ in the open critical strip $0 < \operatorname{Re}(\rho) < 1$, counted with multiplicity. For fixed $x > 1$ the limit exists, and the partial sums converge uniformly for $x$ in any interval $[n_1 + \delta, n_2 - \delta]$, where $n_1 < n_2$ are consecutive prime powers and $\delta > 0$.

## Depends on

- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/von-mangoldt-function.md)
- [The open critical strip](../../zeros-and-the-riemann-hypothesis/zeros-of-the-riemann-zeta-function/open-critical-strip.md)
- [Meromorphy of the Riemann zeta function](../../meromorphic-on-riemann-zeta.md)

## Proof depends on

- [Von Mangoldt function](../../../../arithmetic-functions/multiplicative-functions/mobius-and-von-mangoldt-functions/von-mangoldt-function.md)
- [Riemann–von Mangoldt formula for $N(T)$](riemann-von-mangoldt-formula.md)
- [Basic properties of the Riemann xi function](../../riemann-xi-function/riemann-xi-entire-functional-equation-an.md)

## Expansion

Break the proof into (following Montgomery and Vaughan, Theorem 12.5, p. 400): (1) expressing $\psi_0(x)$ via Perron's discontinuous integral $\frac{1}{2\pi i}\int_{\sigma_0 - iT}^{\sigma_0 + iT} (-\frac{\zeta'}{\zeta}(s))\frac{x^s}{s}\,ds$ with $\sigma_0 > 1$ and horizontal contours at zero-avoiding heights $T_k \in [k, k+1]$ where $|\zeta'/\zeta(\sigma + iT_k)| \ll (\log T_k)^2$; (2) shifting the contour to the vertical line $\sigma = -(2N + 1)$ and letting $N \to \infty$, collecting residues $x$ at $s = 1$, $-x^\rho/\rho$ at each nontrivial zero $\rho$, $-\zeta'(0)/\zeta(0) = -\log(2\pi)$ at $s = 0$, and $-\sum_{m=1}^{\infty} \frac{x^{-2m}}{-2m} = -\tfrac{1}{2}\log(1 - x^{-2})$ from the trivial zeros $s = -2m$ ($m \ge 1$); and (3) showing that the horizontal and Perron truncation errors tend to $0$ as $T \to \infty$ for fixed $x > 1$ (and uniformly on $[n_1 + \delta, n_2 - \delta]$ avoiding prime powers) using $N(T + 1) - N(T) = O(\log T)$.

## Sources

- H. von Mangoldt, *Zu Riemanns Abhandlung "Ueber die Anzahl der Primzahlen unter einer gegebenen Grösse"*, [J. Reine Angew. Math. 114 (1895), 255–305](https://doi.org/10.1515/crll.1895.114.255).
- H. Davenport, [*Multiplicative Number Theory*](https://doi.org/10.1007/978-1-4757-5927-3), 2nd ed., Springer GTM 74 (1980), Chapter 17, pp. 104–109.
- H. L. Montgomery and R. C. Vaughan, [*Multiplicative Number Theory I: Classical Theory*](https://doi.org/10.1017/CBO9780511618314), Cambridge University Press (2007), Theorem 12.5, p. 400.
