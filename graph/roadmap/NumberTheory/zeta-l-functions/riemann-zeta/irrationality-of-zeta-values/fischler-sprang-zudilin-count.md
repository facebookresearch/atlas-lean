# Fischler–Sprang–Zudilin's irrationality-count bound

For an odd integer $s\ge3$, define

$$
N(s)=\#\{k\in\mathbb Z:3\le k\le s,\ k\text{ odd},\ \zeta(k)\notin\mathbb Q\}.
$$

For every real $\varepsilon$ with $0<\varepsilon<1$, there exists an integer $S\ge3$ such that every odd integer $s\ge S$ satisfies

$$
N(s)\ge 2^{(1-\varepsilon)\log s/\log\log s}.
$$

The logarithms are natural. This is the 2019 bound on the number of irrational values, not a lower bound of this size on the dimension of their rational span.

## Depends on

- [The zeta series at integer arguments](zeta-series-at-integers.md)

## Proof depends on

- [The zeta series at integers $k \ge 2$](zeta-series-at-integers.md)
- [Primorial bounds for the Fischler–Sprang–Zudilin construction](fsz-primorial-bounds.md)
- [Distribution of Hurwitz zeta values at integer arguments](hurwitz-zeta-distribution.md)
- [Fischler–Sprang–Zudilin shifted Hurwitz-zeta linear forms and denominators](hypergeometric-linear-forms/fsz-shifted-hurwitz-linear-forms.md)
- [Uniform asymptotics for Fischler–Sprang–Zudilin shifted linear forms](hypergeometric-linear-forms/fsz-uniform-asymptotics.md)
- [Generalized Vandermonde positivity and divisor-sum elimination of odd zeta values](hypergeometric-linear-forms/generalized-vandermonde-positivity-and-elimination.md)
- [Prime-number-theorem asymptotic for $\operatorname{lcm}(1, \dots, n)$](../../../diophantine-approximation/transcendence-irrationality/irrationality-criteria-and-denominators/log-lcm-upto-asymptotic.md)

## Remarks

**The source's claims beyond the statement above.** In §5 (pp. 11–12 of arXiv:1803.08905v2), Fischler, Sprang and Zudilin choose a [primorial](fsz-primorial-bounds.md) $D$ with $\delta$ positive divisors. For sufficiently large odd $s$, this choice makes $s/(D\log D)$ large enough for the [asymptotic estimates](hypergeometric-linear-forms/fsz-uniform-asymptotics.md). Assuming $N(s)<\delta$, the authors select $\delta-1$ odd arguments from $3$ through $s$ that include every argument with an irrational value.

For odd $i$ from $3$ through $s$, let $\rho_i$ be the coefficient of $\zeta(i,j/D)$ in the [shifted form](hypergeometric-linear-forms/fsz-shifted-hurwitz-linear-forms.md) $r_{n,j}$. For each positive divisor $d$ of $D$, the [distribution identity](hurwitz-zeta-distribution.md) gives $\zeta(i)$ the coefficient $\rho_i d^i$ in $\sum_{j=1}^d r_{n,jD/d}$. The [elimination weights](hypergeometric-linear-forms/generalized-vandermonde-positivity-and-elimination.md) cancel the selected terms but leave a nonzero leading multiple of $r_{n,1}$.

Write $\widetilde r_n$ for the resulting form and $A$ for a fixed positive integer clearing the denominators of the remaining zeta values. With $d_{n+1}=\operatorname{lcm}(1,\ldots,n+1)$, the authors obtain integers $A d_{n+1}^{s+1}\widetilde r_n$ for positive $n$ with $Dn$ even. Along these indices they find

$$
0<\lim_{n\to\infty}\left|A d_{n+1}^{s+1}\widetilde r_n\right|^{1/n}
< (e/3)^{s+1}<1,
$$

which rules out the assumed count.

## Sources

- S. Fischler, J. Sprang and W. Zudilin, [*Many odd zeta values are irrational*](https://arxiv.org/abs/1803.08905v2), *Compositio Mathematica* 155 (2019), 938–952. In arXiv:1803.08905v2, Theorem 2 and the comparison with Theorem 1 on p. 3; §1, p. 3, parity convention; §5, pp. 11–12, equations (5.1)–(5.2) and the proof through the final limit.
