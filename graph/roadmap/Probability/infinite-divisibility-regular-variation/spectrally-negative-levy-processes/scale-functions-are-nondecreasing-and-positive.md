# Scale functions are nondecreasing and positive

For every [spectrally negative Lévy process](spectrally-negative-levy-process.md) $X$ and every $q \ge 0$, every [$q$-scale function](scale-function.md) $W^{(q)}$ is nondecreasing on $[0, \infty)$ and $W^{(q)}(x) > 0$ for every $x > 0$.

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$.

## Proof depends on

- [Existence and uniqueness of scale functions](existence-and-uniqueness-of-scale-functions.md): uniqueness, and the representations its existence proof constructs, which give the monotonicity. If $\psi'(0+) > 0$, $W(x) = P_x(\inf_{t \ge 0} X_t \ge 0)/\psi'(0+)$ is nondecreasing in $x$; otherwise $W^{(q)}(x) = e^{\Phi(q)x}W_{\Phi(q)}(x)$, with $W_{\Phi(q)}$ of the first kind, and the limit case $q = 0$, $\psi'(0+) = 0$ is a limit of nondecreasing functions. Positivity then follows from the defining transform: if $W^{(q)}(x_0) = 0$ for some $x_0 > 0$, then $W^{(q)}$ vanishes on $[0, x_0]$, so $1/(\psi(\beta) - q) \le e^{-(\beta - \beta_0)x_0}/(\psi(\beta_0) - q)$ for $\beta \ge \beta_0 > \Phi(q)$, which fails for large $\beta$ because $\psi(\beta) = O(\beta^2)$ by the formula for $\psi$. The source proves more, strict monotonicity (Lemma 2.3), from the excursion representation (2.17).

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Lemma 2.3 (for every $q \ge 0$, $W^{(q)}$ is continuous and strictly increasing), which with $W^{(q)} \ge 0$ gives the statement.
- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3 (the scale function is described there as continuous and strictly increasing on $[0, \infty)$).
