# One-sided downward exit identity

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$, right inverse $\Phi$ and [$q$-scale functions](scale-function.md) $W^{(q)}$ and $Z^{(q)}$, let $q > 0$ and $\tau_0^- = \inf\{t > 0 : X_t < 0\}$. Then for every $x \in \mathbb R$

$$E_x\bigl[e^{-q\tau_0^-}\mathbf 1_{\{\tau_0^- < \infty\}}\bigr] = Z^{(q)}(x) - \frac{q}{\Phi(q)} W^{(q)}(x).$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, $\psi$ and $\Phi$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$ and $Z^{(q)}$.

## Proof depends on

- [Wiener–Hopf factorization for spectrally negative Lévy processes](wiener-hopf-factorization-for-spectrally-negative-levy-processes.md): the law of $-\inf_{s \le e_q} X_s$ at an independent exponential time $e_q$ of rate $q$, $P(-\inf_{s \le e_q} X_s \in dx)$ $= \frac{q}{\Phi(q)}W^{(q)}(dx) - qW^{(q)}(x)\,dx$ on $[0, \infty)$. Then $E_x[e^{-q\tau_0^-}\mathbf 1_{\{\tau_0^- < \infty\}}]$ $= P(-\inf_{s \le e_q} X_s > x)$, which integrates to the stated formula.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Theorem 2.6 (i), equation (2.28), and its sketch proof (2.32).
