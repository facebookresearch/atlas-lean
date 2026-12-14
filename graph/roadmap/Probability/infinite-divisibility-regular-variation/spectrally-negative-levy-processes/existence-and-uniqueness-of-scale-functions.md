# Existence and uniqueness of scale functions

For every [spectrally negative Lévy process](spectrally-negative-levy-process.md) $X$ and every $q \ge 0$ there is exactly one [$q$-scale function](scale-function.md) $W^{(q)}$: a function vanishing on $(-\infty, 0)$, right-continuous on $[0, \infty)$, with $\int_0^\infty e^{-\beta x} W^{(q)}(x)\, dx = 1/(\psi(\beta) - q)$ for every $\beta > \Phi(q)$.

## Depends on

- [Scale functions of a spectrally negative Lévy process](scale-function.md): the object whose existence and uniqueness is asserted.

## Proof depends on

- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../Analysis/harmonic-analysis/integral-transforms/laplace-transform/laplace-transforms-at-the-nonnegative-integers/laplace-values-at-integers-determine-finite-measures.md): uniqueness. For $\beta_0 > \Phi(q)$, two such functions $W_1, W_2$ give finite measures $e^{-\beta_0 x} W_i(x)\, dx$ on $[0, \infty)$ whose Laplace transforms agree at every $k \ge 0$, so the measures are equal, $W_1 = W_2$ almost everywhere, and right continuity gives $W_1 = W_2$ on $[0, \infty)$.
- [Wiener–Hopf factorization for spectrally negative Lévy processes](wiener-hopf-factorization-for-spectrally-negative-levy-processes.md): existence when $\psi'(0+) > 0$. Then $W(x) = P_x(\inf_{t \ge 0} X_t \ge 0)/\psi'(0+)$ has the required transform, since $E[e^{\beta \inf_t X_t}] = \psi'(0+)\beta/\psi(\beta)$ is the limit $q \downarrow 0$ of the transform of $\inf_{s \le e_q} X_s$.
- [Exponential change of measure for a spectrally negative Lévy process](exponential-change-of-measure.md): existence when $q > 0$, or $q = 0$ and $\psi'(0+) < 0$. Under $P^{c}$ with $c = \Phi(q)$, $X$ is spectrally negative with exponent $\psi(\cdot + \Phi(q)) - q$, whose right derivative at $0$ is $\psi'(\Phi(q)) > 0$, and $W^{(q)}(x) = e^{\Phi(q)x}W_{\Phi(q)}(x)$ with $W_{\Phi(q)}$ from the first case.
- [Limit of the tilted scale functions as $q$ tends to zero](limit-of-the-tilted-scale-functions-as-q-tends-to-zero.md): existence when $q = 0$ and $\psi'(0+) = 0$. The measures $W_{\Phi(q)}(dx)$, whose transforms are $\beta/(\psi(\beta + \Phi(q)) - q)$ by the previous case, converge to a measure $W^*$ with transform $\beta/\psi(\beta)$, and $W(x) = W^*[0, x]$ is the scale function, by integration by parts.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Theorem 2.1 with its proof, and Section 2.1 (equations (2.2)–(2.7)).
