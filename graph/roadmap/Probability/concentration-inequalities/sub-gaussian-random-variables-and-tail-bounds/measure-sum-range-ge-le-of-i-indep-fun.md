# Tail bound for a sum of independent sub-Gaussian variables

Let $\mu$ be a probability measure on a measurable space $\Omega$, let $c \ge 0$ and $n$ a natural number, and let
$X_0, X_1, \dots \colon \Omega \to \mathbb R$ be mutually independent under $\mu$, $X_i$ having a
[sub-Gaussian moment-generating function](has-subgaussian-mgf.md) with parameter $c$ with respect to $\mu$ for every
$i < n$. Then, for every $\varepsilon \ge 0$,

$$
\mu\Big(\Big\{\omega : \varepsilon \le \sum_{i=0}^{n-1} X_i(\omega)\Big\}\Big) \le \exp\Big(-\frac{\varepsilon^2}{2 n c}\Big),
$$

where the quotient is read as $0$ when $n c = 0$, so that the bound is then $1$.
