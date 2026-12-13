# Partial-fraction linear form in odd zeta values for the Ball–Rivoal series

Let $a \ge 4$ be an even integer, let $1 \le r < a / 2$, and let $n \ge 1$. Expanding the Ball–Rivoal rational function into partial fractions

$$
R_n(t) = \sum_{i=0}^{n} \sum_{j=1}^{a} \frac{c_{i,j}}{(t + i)^j}
$$

with $c_{i,j} \in \mathbb{Q}$ and setting $P_j(z) = \sum_{i=0}^{n} c_{i,j} z^i$ ($1 \le j \le a$) and $P_0(z) = -\sum_{\ell=0}^{n-1} \bigl(\sum_{i=\ell+1}^{n} \sum_{j=1}^{a} c_{i,j} (i - \ell)^{-j}\bigr) z^{\ell}$, one has $R_n(-t - n) = -R_n(t)$, hence $P_j(1) = 0$ for every even $j \in \{2, 4, \dots, a\}$ as well as $P_1(1) = 0$. Consequently,

$$
S_n(1) = P_0(1) + \sum_{k=1}^{(a - 2)/2} P_{2k + 1}(1)\, \zeta(2k + 1)
$$

is a rational linear form in $1, \zeta(3), \zeta(5), \dots, \zeta(a - 1)$ with no even zeta terms.

## Depends on

- [Ball–Rivoal very-well-poised hypergeometric series](ball-rivoal-well-poised-series.md)
- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof depends on

- [Ball–Rivoal very-well-poised hypergeometric series](ball-rivoal-well-poised-series.md)
- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)

## Proof route

For $|z| > 1$, substituting the partial-fraction expansion into $S_n(z) = \sum_{k=1}^{\infty} R_n(k) z^{-k}$ and shifting $k + i \mapsto m$ yields $S_n(z) = P_0(z) + \sum_{j=1}^{a} P_j(z) \operatorname{Li}_j(1/z)$. Since $R_n(t) = O(t^{-2})$ at infinity, its residue at $\infty$ vanishes, so $P_1(1) = \sum_{i=0}^{n} c_{i,1} = 0$, removing the logarithmic singularity of $\operatorname{Li}_1(1/z)$ as $z \to 1^+$. Under $t \mapsto -t - n$, the factor $(t + n/2)$ negates, $(t)_{n+1}^a$ picks up $(-1)^{a(n+1)} = 1$ (since $a$ is even), and $(t - rn)_{rn}(t + n + 1)_{rn}$ is invariant, giving $R_n(-t - n) = -R_n(t)$. Uniqueness of partial fractions forces $c_{n-i,j} = (-1)^{j+1} c_{i,j}$, so $P_j(1) = (-1)^{j+1} P_j(1)$ vanishes for every even $j$. Taking $z \to 1^+$ by Abel's theorem yields the odd-zeta linear form.

## Sources

- K. Ball and T. Rivoal, [*Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*](https://doi.org/10.1007/s002220100168), *Inventiones Mathematicae* 146 (2001), pp. 193–207, Lemme 1.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), Proposition 1(1) and §2.3.2–§2.3.3.
