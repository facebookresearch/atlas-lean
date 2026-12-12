# Marcinkiewicz's theorem on exponential-polynomial characteristic functions

If a characteristic function is the exponential of a polynomial, the polynomial has degree at most two, so the law is normal or degenerate.

**Theorem (Marcinkiewicz).** Let $\mu$ be a probability measure on $\mathbb{R}$ with characteristic function $\phi(t)=\int e^{itx}\mu(dx)$, and suppose there is a polynomial $P$ with complex coefficients such that

$$
\phi(t)=\exp\big(P(t)\big)\quad\text{for every }t\in\mathbb{R}.
$$

Then $\deg P\le2$. Consequently $\mu$ is Gaussian, where a point mass counts as a Gaussian law of variance zero. In particular, a law with moments of all orders whose cumulants vanish beyond some order is Gaussian in this sense.

## Expansion

Since $\phi$ is the exponential of an entire function of finite order, $\mu$ has moments of all orders and $\phi$ extends to an entire function satisfying $|\phi(t+is)|\le\phi(is)$ for real $t,s$. If $\deg P=n\ge3$, one chooses a direction in the complex plane in which $\operatorname{Re}P$ grows like $|z|^n$ faster than $P(is)$, contradicting this inequality. Pages needed: analytic extension of characteristic functions of laws with exponential moments and the ridge inequality $|\phi(t+is)|\le\phi(is)$.

## Depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Proof depends on

- [Characteristic function of a measure](../characteristic-functions-of-finite-measures/characteristic-function/char-fun.md)

## Sources

- J. Marcinkiewicz, Sur une propriété de la loi de Gauss, Mathematische Zeitschrift 44 (1939), 612-618, main theorem, <https://doi.org/10.1007/BF01210677>
