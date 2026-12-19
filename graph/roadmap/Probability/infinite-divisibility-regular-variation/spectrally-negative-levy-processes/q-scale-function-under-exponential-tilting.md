# The $q$-scale function under exponential tilting

Let $X$ be a [spectrally negative Lévy process](spectrally-negative-levy-process.md) with Laplace exponent $\psi$ and right inverse $\Phi$, let $q \ge 0$, and let $W_{\Phi(q)}$ be the $0$-scale function of $X$ under the [tilted measure](exponential-change-of-measure.md) $P^{\Phi(q)}$. Then

$$W^{(q)}(x) = e^{\Phi(q)x}\, W_{\Phi(q)}(x) \qquad \text{for all } x \in \mathbb R.$$

## Depends on

- [Spectrally negative Lévy process and its Laplace exponent](spectrally-negative-levy-process.md): $X$, $\psi$ and $\Phi$.
- [Scale functions of a spectrally negative Lévy process](scale-function.md): $W^{(q)}$ and $W_{\Phi(q)}$.
- [Exponential change of measure for a spectrally negative Lévy process](exponential-change-of-measure.md): $P^{\Phi(q)}$ and its Laplace exponent.

## Proof depends on

- [The Laplace exponent is strictly convex and unbounded](laplace-exponent-is-strictly-convex-and-unbounded.md): $\Phi(q)$ is the largest root of $\psi(\lambda) = q$, so $\psi(c) = q$, and by the change of measure listed above (with $c = \Phi(q)$) $X$ under $P^c$ is spectrally negative with exponent $\psi_c(\theta) = \psi(\theta + c) - \psi(c) = \psi(\theta + c) - q$; the largest root of $\psi_c = 0$ is $\Phi(q) - c = 0$, so the right inverse of $\psi_c$ vanishes at $0$.
- [Existence and uniqueness of scale functions](existence-and-uniqueness-of-scale-functions.md): existence of $W_c$ for $X$ under $P^c$, and uniqueness of $W^{(q)}$. The function $x \mapsto e^{cx}W_c(x)$ vanishes on $(-\infty, 0)$, is nonnegative and right-continuous on $[0, \infty)$, and for $\beta > \Phi(q)$, since $\beta - c > 0$,

    $$\int_0^\infty e^{-\beta x} e^{cx} W_c(x)\, dx = \int_0^\infty e^{-(\beta - c)x} W_c(x)\, dx = \frac{1}{\psi_c(\beta - c)} = \frac{1}{\psi(\beta) - q};$$

    so it is a $q$-scale function of $X$, and by uniqueness it equals $W^{(q)}$.

## Sources

- R. L. Loeffen, "On optimality of the barrier strategy in de Finetti's dividend problem for spectrally negative Lévy processes", *Annals of Applied Probability* 18(5):1669–1680, 2008, <https://doi.org/10.1214/07-AAP504>, Section 3, relation (1) (stated, with reference to Kyprianou's lecture notes, Chapter 8).
- A. Kuznetsov, A. E. Kyprianou and V. Rivero, "The theory of scale functions for spectrally negative Lévy processes", arXiv:1104.1280v1 [math.PR], 2011, <https://arxiv.org/abs/1104.1280v1>, proof of Theorem 2.1 (the case $q > 0$ is constructed in this form), as read for the existence node.
