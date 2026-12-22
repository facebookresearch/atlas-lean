# Montgomery's form factor for $1 \le |\alpha| < 2$ under RH and Hardy–Littlewood prime pairs

Assuming the Riemann hypothesis together with a uniform Hardy–Littlewood prime-pair asymptotic for $1 \le h \le x$, Montgomery's form factor satisfies $F(\alpha, T) = 1 + o(1)$ uniformly for $1 \le |\alpha| \le 2 - \delta$.

Assume the Riemann hypothesis and the following uniform quantitative Hardy–Littlewood prime-pair hypothesis: for every $\varepsilon > 0$ and every $x \ge 2$, uniformly for integers $1 \le h \le x$ (with $\mathfrak{S}(h) := 0$ for odd $h$; Goldston and Gonek 1998, Section 5, Example 4),

$$
\sum_{n \le x} \Lambda(n)\Lambda(n + h) = \mathfrak{S}(h)\,x + O_\varepsilon\!\left(x^{1/2 + \varepsilon}\right),
\qquad
\mathfrak{S}(h) := 2 C_2 \prod_{\substack{p \mid h \\ p > 2}} \frac{p - 1}{p - 2} \quad (h \text{ even}),
$$

where $\mathfrak{S}(h)$ is the singular series of the Hardy–Littlewood $2$-tuple $(0, h)$ and $C_2 = \prod_{p > 2}\bigl(1 - (p - 1)^{-2}\bigr)$ is the twin-prime constant. Then for every fixed $\delta \in (0, 1)$, uniformly for $1 \le |\alpha| \le 2 - \delta$,

$$
F(\alpha, T) = 1 + o(1) \qquad (T \to \infty).
$$

## Depends on

- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [The Hardy–Littlewood singular series](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-singular-series.md)
- [Hardy–Littlewood prime-tuple conjecture](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-prime-tuple-conjecture.md)

## Proof depends on

- [Montgomery's pair-correlation form factor $F(\alpha, T)$](../pair-correlation-and-zero-statistics/montgomery-form-factor.md)
- [Statement of the Riemann hypothesis](../../riemann-hypothesis-statement.md)
- [Montgomery's pair-correlation theorem for $|\alpha| < 1$](../pair-correlation-and-zero-statistics/montgomery-pair-correlation-theorem.md)
- [The Hardy–Littlewood singular series](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-singular-series.md)
- [Hardy–Littlewood prime-tuple conjecture](../../../../distribution-of-primes/prime-patterns/hardy-littlewood-prime-tuples-conjecture/hardy-littlewood-prime-tuple-conjecture.md)

## Expansion

Break the proof into (following Goldston and Gonek 1998, Section 5, Example 4, pp. 188–191): (1) applying Goldston–Gonek's mean-value theorem for long Dirichlet polynomials ($N = T^\alpha > T$) to the prime sum arising from Montgomery's explicit formula, expressing the off-diagonal contribution via weighted averages of $\sum_{n \le x} \Lambda(n)\Lambda(n + h)$; (2) substituting the uniform Hardy–Littlewood prime-pair asymptotic $\mathfrak{S}(h)\,x + O_\varepsilon(x^{1/2 + \varepsilon})$ across $1 \le h \le x$; (3) evaluating the resulting weighted singular-series average to show that the off-diagonal main term cancels the excess growth beyond $|\alpha| = 1$, yielding $F(\alpha, T) = 1 + o(1)$ for $1 \le |\alpha| \le 2 - \delta$; and (4) tracking how the $O_\varepsilon(x^{1/2 + \varepsilon})$ error bound limits the deduction to $|\alpha| < 2$.

## Sources

- D. A. Goldston and S. M. Gonek, *Mean value theorems for long Dirichlet polynomials and tails of Dirichlet series*, [Acta Arith. 84 (1998), no. 2, 155–192](https://bibliotekanauki.pl/articles/1390767.pdf), Section 5, Example 4, equations (70)–(71), pp. 188–191.
- H. L. Montgomery, *The pair correlation of zeros of the zeta function*, in *Analytic Number Theory* (St. Louis, 1972), [Proc. Symp. Pure Math. 24 (1973), 181–193](https://public.websites.umich.edu/~hlm/paircor1.pdf), Section 3, pp. 188–192.
