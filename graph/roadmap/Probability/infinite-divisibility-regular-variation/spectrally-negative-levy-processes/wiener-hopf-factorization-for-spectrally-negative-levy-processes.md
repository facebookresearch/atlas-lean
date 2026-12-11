# Wiener–Hopf factorization for spectrally negative Lévy processes

This node covers the Wiener–Hopf factorization of a [spectrally negative Lévy process](spectrally-negative-levy-process.md) $X$ with Laplace exponent $\psi$ and right inverse $\Phi$, at an independent exponential time $e_q$ of rate $q > 0$: $\bar X = \sup_{s \le e_q} X_s$ and $\bar X - X_{e_q}$ are independent, $\bar X$ is exponentially distributed with parameter $\Phi(q)$, $\bar X - X_{e_q}$ has the law of $-\inf_{s \le e_q} X_s$, and

$$E\bigl[e^{-\beta(\bar X - X_{e_q})}\bigr] = \frac{q}{\Phi(q)}\,\frac{\beta - \Phi(q)}{\psi(\beta) - q} \qquad (\beta \ge 0,\ \beta \ne \Phi(q));$$

in terms of scale functions, $P(-\inf_{s \le e_q} X_s \in dx)$ $= \frac{q}{\Phi(q)}W^{(q)}(dx) - qW^{(q)}(x)\,dx$ on $[0, \infty)$. A good expansion adds pages for the exponential law of $\bar X$ (optional stopping of $e^{\Phi(q)X_t - qt}$ at first passage, with upward creeping), the independence of $\bar X$ and $\bar X - X_{e_q}$ (excursions from the maximum), the transform of $\bar X - X_{e_q}$, and its limit as $q \downarrow 0$, and then retires this node.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, $\psi$ and $\Phi$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$.

## Proof depends on

This node is to be expanded; its proof is the work of the expansion.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Section 2.1, paragraph "The Wiener–Hopf factorization" (independence at $e_q$, identity (2.4), the exponential law of the supremum), Corollary 2.2, and the sketch proof of Theorem 2.6.
