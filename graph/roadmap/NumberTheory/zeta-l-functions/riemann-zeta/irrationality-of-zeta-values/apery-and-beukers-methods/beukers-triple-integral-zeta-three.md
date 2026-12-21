# Beukers's triple integral representation for $\zeta(3)$

For every natural number $n$, Beukers's triple integral connects the shifted Legendre polynomial $P_n$ to Apéry's $\zeta(3)$ sequences $b_n$ (denoted `a` in [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)) and $a_n$ (denoted `b` in [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)) via

$$
\int_0^1 \int_0^1 \int_0^1 \frac{x^n(1 - x)^n y^n(1 - y)^n z^n(1 - z)^n}{\bigl(1 - (1 - xy)z\bigr)^{n+1}}\, dx\, dy\, dz = \int_0^1 \int_0^1 \frac{-\log(xy)}{1 - xy}\, P_n(x) P_n(y)\, dx\, dy = 2(b_n \zeta(3) - a_n).
$$

Consequently, $0 < 2(b_n \zeta(3) - a_n) \le 2(\sqrt{2} - 1)^{4n} \zeta(3)$ and $2 d_n^3 (b_n \zeta(3) - a_n) \in 2 d_n^3 \mathbb{Z}\zeta(3) + \mathbb{Z}$, giving Beukers's direct proof of the irrationality of $\zeta(3)$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Shifted Legendre polynomials](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)

## Proof depends on

- [Rodrigues’ formula without factorial denominators](../../../../../Algebra/orthogonal-polynomials/shifted-legendre-polynomials/integral-rodrigues-formula.md)
- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Shifted Legendre polynomials](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md)
- [A](../../../../diophantine-approximation/transcendence-irrationality/sequences/a.md)
- [B](../../../../diophantine-approximation/transcendence-irrationality/sequences/b.md)
- [Orthogonality and $L^2$-norm of shifted Legendre polynomials](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-orthogonality.md)
- [Denominator lemma for Beukers's logarithmic double integral](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/beukers-logarithmic-integral-denominator-lemma.md)
- [Maximum of the three-dimensional Beukers kernel](beukers-three-dimensional-maximum.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Irrational Of Int Linear Forms](../../../../diophantine-approximation/transcendence-irrationality/irrational-of-tendsto-int-linear-forms.md)

## Proof route

Write $\frac{-\log(xy)}{1 - xy} = \int_0^1 \frac{dz}{1 - (1 - xy)z}$, apply Rodrigues's formula to $P_n(y)$ with $n$-fold integration by parts in $y$, substitute $w = (1 - z)/(1 - (1 - xy)z)$ (which maps $(0, 1)$ bijectively to $(0, 1)$ and cancels $y^n$), and then apply Rodrigues's formula to $P_n(x)$ with $n$-fold integration by parts in $x$ to obtain the triple integral. Expanding $P_n(x) P_n(y)$ and applying the logarithmic denominator lemma yields $2 b_n \zeta(3) - 2 a_n$ with $b_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{n+k}{k}^2$ and $2 d_n^3 a_n \in \mathbb{Z}$. Bounding $f_3(x, y, z)^n \le (\sqrt{2} - 1)^{4n}$ against $\int_{[0,1]^3} (1 - (1 - xy)z)^{-1}\,dx\,dy\,dz = 2\zeta(3)$ gives $0 < 2(b_n \zeta(3) - a_n) \le 2(\sqrt{2} - 1)^{4n}\zeta(3)$. Since $e^3(\sqrt{2} - 1)^4 < 1$, multiplying by $d_n^3$ gives nonzero integer linear forms tending to $0$.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, Theorem 2 and pp. 270–272.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), §1.3.
