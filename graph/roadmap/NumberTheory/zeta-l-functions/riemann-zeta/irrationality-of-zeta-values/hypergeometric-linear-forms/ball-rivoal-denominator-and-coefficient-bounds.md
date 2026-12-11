# Denominator and coefficient bounds for Ball–Rivoal linear forms

Let $a \ge 4$ be an even integer, let $1 \le r < a / 2$, and let $P_0(z), P_1(z), \dots, P_a(z) \in \mathbb{Q}[z]$ be the partial-fraction polynomials of the Ball–Rivoal rational function $R_n(t)$ for $n \ge 1$. With $d_n = \operatorname{lcm}\{1, 2, \dots, n\}$, every $j \in \{0, 1, \dots, a\}$ satisfies

$$
d_n^{a - j} P_j(z) \in \mathbb{Z}[z]
$$

(in particular, $d_n^a P_j(1) \in \mathbb{Z}$ for all $j \in \{0, 3, 5, \dots, a - 1\}$), and for every $z \in \mathbb{C}$ and $j \in \{0, 1, \dots, a\}$,

$$
\limsup_{n \to \infty} |P_j(z)|^{1/n} \le 2^{a - 2r} (2r + 1)^{2r + 1} \max(1, |z|).
$$

## Depends on

- [Partial-fraction linear form in odd zeta values for the Ball–Rivoal series](ball-rivoal-odd-zeta-linear-form.md)

## Proof depends on

- [Ball–Rivoal very-well-poised hypergeometric series](ball-rivoal-well-poised-series.md)
- [Partial-fraction linear form in odd zeta values for the Ball–Rivoal series](ball-rivoal-odd-zeta-linear-form.md)

## Proof route

Factor $R_n(t) = (2t + n) \cdot H(t)^{a - 2r} \prod_{s=1}^{r} F_s(t) G_s(t)$, where $H(t) = n! / (t)_{n+1}$, $F_s(t) = (t - sn)_n / (t)_{n+1}$, and $G_s(t) = (t + sn + 1)_n / (t)_{n+1}$ each have simple poles at $t = 0, -1, \dots, -n$ with integer residues (products of binomial coefficients). Multiplying simple-pole fractions iteratively via $\frac{1}{(t+i)(t+i')} = \frac{1}{i'-i}\bigl(\frac{1}{t+i} - \frac{1}{t+i'}\bigr)$ introduces at most one factor dividing $d_n$ each time the pole order drops by $1$, yielding $d_n^{a-j} c_{i,j} \in \mathbb{Z}$ for all $1 \le j \le a$ and $d_n^a P_0(z) \in \mathbb{Z}[z]$. For the upper bound on $|c_{i,j}|$, apply Cauchy's integral formula $c_{i,j} = \frac{1}{2\pi i} \oint_{|t+i|=1/2} R_n(t)(t+i)^{j-1}\,dt$ and bound the Pochhammer products via Stirling's formula, obtaining $2^{a-2r}(2r+1)^{2r+1}$ as the exponential rate.

## Sources

- K. Ball and T. Rivoal, [*Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*](https://doi.org/10.1007/s002220100168), *Inventiones Mathematicae* 146 (2001), pp. 193–207, Lemmes 4–5.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), Proposition 1(2)–(3) and Lemmes 2–3.
