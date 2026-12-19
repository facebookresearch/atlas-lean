# Uniform asymptotics for Fischler–Sprang–Zudilin shifted linear forms

Let $s$ and $D$ be positive integers with $s$ odd, $D \ge 2$, and $s \ge 3D$. There exists an absolute constant $C > 0$ such that whenever $s / (D \log D) \ge C$, the polynomial

$$
(X + 3)^D (X + 1)^{s + 1} - X^D (X + 2)^{s + 1}
$$

has a unique positive real root $x_0 > 0$, and the shifted Fischler–Sprang–Zudilin linear forms $r_{n,j} > 0$ satisfy, along positive integers $n$ with $Dn$ even,

$$
\lim_{\substack{n \to \infty \\ Dn\ \text{even}}} r_{n,j}^{1/n} = g(x_0) < 3^{-(s + 1)}
\qquad\text{and}\qquad
\lim_{\substack{n \to \infty \\ Dn\ \text{even}}} \frac{r_{n,j'}}{r_{n,j}} = 1
$$

for all $j, j' \in \{1, \dots, D\}$, where

$$
g(x) = D^{3D}\, \frac{(x + 3)^{3D} (x + 1)^{s + 1}}{(x + 2)^{2(s + 1)}}.
$$

Because $3 > e$, the bound $g(x_0) < 3^{-(s+1)}$ guarantees exponential decay $e^{s+1} g(x_0) < (e/3)^{s+1} < 1$ after clearing denominators by $d_{n+1}^{s+1}$.

## Depends on

- [FSZ shifted Hurwitz-zeta linear forms](fsz-shifted-hurwitz-zeta-linear-forms.md)
- [FSZ denominators of the linear-form coefficients](fsz-denominators-of-the-linear-form-coefficients.md)

## Proof depends on

- [FSZ shifted Hurwitz-zeta linear forms](fsz-shifted-hurwitz-zeta-linear-forms.md)
- [FSZ denominators of the linear-form coefficients](fsz-denominators-of-the-linear-form-coefficients.md)

## Proof route

Write $r_{n,j} = \sum_{k=0}^{\infty} c_{k,j}$ with $c_{k,j} = R_n(n + k + j/D) > 0$ (terms with $1 \le m \le n$ vanish since $m + j/D$ is a numerator root). For $k \sim \kappa n$, the term ratio $c_{k+1,j} / c_{k,j}$ tends to $f(\kappa) = ((\kappa + 3)/\kappa)^D ((\kappa + 1)/(\kappa + 2))^{s+1}$, which decreases on $(0, x_1]$ and increases on $[x_1, \infty)$ from $+\infty$ to $1$, yielding a unique positive root $x_0$ of $f(x_0) = 1$. Stirling's formula gives $c_{\lfloor x_0 n \rfloor, j}^{1/n} \to g(x_0)$ and $c_{k, j+1} / c_{k, j} \to f(x_0)^{1/D} = 1$ uniformly for $|k/n - x_0| \le 3\varepsilon$, while geometric decay bounds the tails outside this window. Finally, testing $a = 4 \cdot 2^{-(s+1)/D}$ shows $x_0 < a < 1/2$, which gives $\log g(x_0) < -(s+1)\log 3$ once $s / (D \log D)$ is sufficiently large.

## Sources

- S. Fischler, J. Sprang, and W. Zudilin, [*Many odd zeta values are irrational*](https://doi.org/10.1112/S0010437X1900722X), *Compositio Mathematica* 155 (2019), no. 5, pp. 938–952 ([arXiv:1803.08905v2](https://arxiv.org/abs/1803.08905v2)), Lemma 4.1.
