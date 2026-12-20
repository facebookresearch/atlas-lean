# Ball–Rivoal very-well-poised hypergeometric series

For an even integer $a \ge 4$, an integer $r$ with $1 \le r < a / 2$, and a positive integer $n \ge 1$, the Ball–Rivoal rational function is

$$
R_n(t) = 2\, n!^{a - 2r} \left(t + \frac{n}{2}\right) \frac{(t - rn)_{rn}\, (t + n + 1)_{rn}}{(t)_{n+1}^a},
$$

where $(x)_m = \prod_{j=0}^{m-1} (x + j)$ is the ascending Pochhammer symbol. For every $z \in \mathbb{C}$ with $|z| \ge 1$, the Ball–Rivoal series is

$$
S_n(z) = \sum_{k=1}^{\infty} R_n(k)\, z^{-k}.
$$

Because $a$ is even and $r < a / 2$, one has $a - 2r \ge 2$, so the degree excess of the denominator over the numerator is $(a - 2r)n + a - 1 \ge 5$; hence $R_n(k) = O(k^{-5})$ and $S_n(z)$ converges absolutely for all $|z| \ge 1$. Because $(k - rn)_{rn}$ vanishes for $1 \le k \le rn$, the sum starts at $k = rn + 1$ and equals a multiple of a very-well-poised generalized hypergeometric series ${ }_{a+3}F_{a+2}$ evaluated at $z^{-1}$.

## Depends on

- [The rising factorial as a polynomial over a semiring](../../../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/rising-factorial-polynomial.md)
- [Generalized hypergeometric series](../../../../../Analysis/special-functions/hypergeometric-functions/generalized-hypergeometric-series/generalized-hypergeometric-series.md)

## Proof depends on

- [All roots of a rising factorial over a ring without zero divisors](../../../../../Algebra/orthogonal-polynomials/rising-and-falling-factorial-polynomials/rising-roots.md)

## Sources

- K. Ball and T. Rivoal, [*Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*](https://doi.org/10.1007/s002220100168), *Inventiones Mathematicae* 146 (2001), pp. 193–207, §2.
- T. Rivoal, *La fonction zêta de Riemann prend une infinité de valeurs irrationnelles aux entiers impairs*, *Comptes Rendus de l'Académie des Sciences de Paris*, Série I, 331 (2000), pp. 267–270 ([arXiv:math/0008051v1](https://arxiv.org/abs/math/0008051v1)).
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), §2.2–§2.3.
