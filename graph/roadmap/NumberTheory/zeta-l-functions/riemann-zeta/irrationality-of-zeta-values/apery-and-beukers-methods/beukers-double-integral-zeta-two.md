# Beukers's double integral representation for $\zeta(2)$

For every natural number $n$, Beukers's double integral relates the $n$-th shifted Legendre polynomial $P_n$ to Apéry's $\zeta(2)$ sequences $b_n^{(2)}, a_n^{(2)}$ by

$$
(-1)^n \int_0^1 \int_0^1 \frac{x^n (1 - x)^n y^n (1 - y)^n}{(1 - xy)^{n+1}}\, dx\, dy = \int_0^1 \int_0^1 \frac{P_n(x)(1 - y)^n}{1 - xy}\, dx\, dy = b_n^{(2)} \zeta(2) - a_n^{(2)}.
$$

Moreover, $d_n^2 \bigl(b_n^{(2)} \zeta(2) - a_n^{(2)}\bigr) \in d_n^2 \mathbb{Z}\zeta(2) + \mathbb{Z}$ and

$$
0 < \bigl|b_n^{(2)} \zeta(2) - a_n^{(2)}\bigr| \le \left(\frac{\sqrt{5} - 1}{2}\right)^{5n} \zeta(2),
$$

giving an elementary proof of the irrationality of $\zeta(2)$ via $\varphi^{-5} e^2 < 1$.

## Depends on

- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Shifted Legendre polynomials](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md)
- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)

## Proof depends on

- [Rodrigues’ formula without factorial denominators](../../../../../Algebra/orthogonal-polynomials/shifted-legendre-polynomials/integral-rodrigues-formula.md)
- [Exact degree of a shifted Legendre polynomial over the integers](../../../../../Algebra/orthogonal-polynomials/shifted-legendre-polynomials/degree-over-the-integers.md)
- [The zeta series at integers $k \ge 2$](../zeta-series-at-integers.md)
- [Shifted Legendre polynomials](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/shifted-legendre-polynomials.md)
- [Apéry sequences for $\zeta(2)$](apery-zeta-two-sequences.md)
- [Denominator lemma for Beukers's double integral](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/beukers-double-integral-denominator-lemma.md)
- [Maximum of the two-dimensional Beukers kernel](beukers-two-dimensional-maximum.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)
- [Irrational Of Int Linear Forms](../../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/irrational-of-tendsto-int-linear-forms.md)

## Proof route

Substitute Rodrigues's formula $P_n(x) = \frac{1}{n!} \frac{d^n}{dx^n}(x^n(1-x)^n)$ into the middle integral and integrate by parts $n$ times with respect to $x$; since $\frac{\partial^n}{\partial x^n}(1 - xy)^{-1} = n!\, y^n (1 - xy)^{-(n+1)}$ and the boundary terms vanish, this produces the first integral. Expanding $P_n(x)(1-y)^n \in \mathbb{Z}[x, y]$ of degree at most $n$ in each variable and applying the double-integral denominator lemma yields $b_n^{(2)} \zeta(2) - a_n^{(2)}$ with $b_n^{(2)} = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{n+k}{k}$ and $d_n^2 a_n^{(2)} \in \mathbb{Z}$ (the rational part agrees with Apéry's $a_n^{(2)}$ by direct evaluation or uniqueness of the recurrence). Bounding $\bigl(\frac{x(1-x)y(1-y)}{1-xy}\bigr)^n \le \varphi^{-5n}$ against $\int_0^1\int_0^1 (1-xy)^{-1}\,dx\,dy = \zeta(2)$ gives the exponential upper bound, and multiplying by $d_n^2 = e^{(2+o(1))n}$ yields nonzero integer linear forms tending to $0$.

## Sources

- F. Beukers, [*A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*](https://doi.org/10.1112/blms/11.3.268), *Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272, Theorem 1 and pp. 269–270.
