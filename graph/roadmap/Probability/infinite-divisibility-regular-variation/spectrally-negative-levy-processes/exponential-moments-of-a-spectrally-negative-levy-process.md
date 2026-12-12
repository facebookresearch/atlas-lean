# Exponential moments of a spectrally negative Lévy process

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$. Then for every $\lambda \ge 0$ and $t \ge 0$, $e^{\lambda X_t}$ is integrable and

$$E\bigl[e^{\lambda X_t}\bigr] = e^{t\psi(\lambda)}.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$ and $\psi$.

## Proof depends on

- [Lévy–Khintchin representation on the real line](../levy-khintchin.md): the characteristic function of $X_1$, from which the identity follows at imaginary arguments.
- [Lévy–Khintchin formula for a Lévy process](levy-khintchin-formula-for-a-levy-process.md): $E[e^{i\theta X_t}] = e^{t\kappa(\theta)}$ for real $\theta$. As $\nu$ is carried by $(-\infty, 0)$, both sides extend analytically to $\theta$ in the lower half plane and continuously up to the real line, and $\theta = -i\lambda$ gives $E[e^{\lambda X_t}] = e^{t\psi(\lambda)}$, by uniqueness of analytic continuation.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 1.1, equations (1.2) and (1.3) (the source writes the exponent with the truncation $\mathbf 1_{\{|x| < 1\}}$ and drift $-\mu$; it is the same function as $\psi$, the drifts differing by $\nu(\{-1\})$).
