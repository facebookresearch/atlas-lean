# Asymptotic decay of the Ball–Rivoal hypergeometric series

Let $a \ge 4$ be an even integer, let $1 \le r < a / 2$, and let $z \in \mathbb{R}$ satisfy $z \ge 1$. Then the polynomial

$$
Q_{r, a, z}(s) = r s^{a + 2} - (r + 1) s^{a + 1} + (r + 1) z s - r z
$$

has a unique root $s_0$ in the open interval $\bigl(\frac{r}{r+1}, 1\bigr)$ (and no other root in $[0, 1)$), and the Ball–Rivoal series $S_n(z) = \sum_{k=1}^{\infty} R_n(k) z^{-k}$ satisfies

$$
\lim_{n \to \infty} |S_n(z)|^{1/n} = \phi_{r, a, z} = \bigl((r + 1) s_0 - r\bigr)^r (r + 1 - r s_0)^{r + 1} (1 - s_0)^{a - 2r} \le \frac{2^{r + 1}}{z^r\, r^{a - 2r}}.
$$

At $z = 1$, $S_n(1) > 0$ for every $n \ge 1$, and the exact limit $\lim_{n \to \infty} S_n(1)^{1/n} = \phi_{r, a, 1} \in (0, 1)$ supplies the smallness hypothesis of Nesterenko's criterion.

## Depends on

- [Ball–Rivoal very-well-poised hypergeometric series](ball-rivoal-well-poised-series.md)

## Proof depends on

- [Ball–Rivoal very-well-poised hypergeometric series](ball-rivoal-well-poised-series.md)

## Proof route

Either apply Laplace's method to the $(a + 1)$-fold Euler-type integral representation of $S_n(z)$ over $[0, 1]^{a+1}$, whose integrand kernel $\prod_{j=1}^{a+1} t_j^r (1 - t_j) / (z - t_1 \cdots t_{a+1})^{2r+1}$ is maximized along the symmetric diagonal $t_1 = \dots = t_{a+1} = s$ where $Q_{r,a,z}(s) = 0$, or directly locate the maximal term $k \sim x_0 n$ ($x_0 > r$) of the positive series $\sum_{k = rn + 1}^{\infty} R_n(k) z^{-k}$ using the consecutive-term ratio and Stirling's formula. Both routes determine the unique interior critical point $s_0 \in (r/(r+1), 1)$ and establish the exact $n$-th root limit $\phi_{r, a, z} \le 2^{r+1} / (z^r r^{a - 2r})$.

## Sources

- K. Ball and T. Rivoal, [*Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*](https://doi.org/10.1007/s002220100168), *Inventiones Mathematicae* 146 (2001), pp. 193–207, Lemme 3.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), Lemme 1.
