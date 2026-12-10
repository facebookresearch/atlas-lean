# Scale functions are nondecreasing and positive

For every [spectrally negative Lévy process](spectrally-negative-levy-process.md) $X$ and every $q \ge 0$, every [$q$-scale function](scale-function.md) $W^{(q)}$ is nondecreasing on $[0, \infty)$ and $W^{(q)}(x) > 0$ for every $x > 0$.

## Depends on

- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$.

## Proof depends on

- [Existence and uniqueness of scale functions](existence-and-uniqueness-of-scale-functions.md): uniqueness, and the representations its existence proof constructs. If $\psi'(0+) > 0$, $W(x) = P_x(\inf_{t \ge 0} X_t \ge 0)/\psi'(0+)$ is nondecreasing in $x$ and positive for $x > 0$; otherwise $W^{(q)}(x) = e^{\Phi(q)x}W_{\Phi(q)}(x)$, with $W_{\Phi(q)}$ of the first kind, and the limit case $q = 0$, $\psi'(0+) = 0$ is a limit of nondecreasing functions.

## Sources

- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, Lemma 2.3 (for every $q \ge 0$, $W^{(q)}$ is continuous and strictly increasing), which with $W^{(q)} \ge 0$ gives the statement.
- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3 ("characterized on $[0, \infty)$ as a strictly increasing and continuous function").
