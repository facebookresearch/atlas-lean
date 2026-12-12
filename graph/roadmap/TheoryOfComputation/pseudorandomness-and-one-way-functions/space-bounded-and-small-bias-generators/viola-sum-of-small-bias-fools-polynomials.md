# Viola: the sum of d small-bias generators fools degree-d polynomials

Viola proved that the bitwise sum of d independent small-bias distributions fools every polynomial of degree d over the two-element field.

**Theorem (Viola, 2009).** Let $d \ge 1$ and let $Y_1, \dots, Y_d$ be independent $\varepsilon$-biased distributions on $\mathbb{F}_2^n$, that is, $|\mathbb{E}(-1)^{\langle a, Y_i \rangle}| \le \varepsilon$ for every nonzero $a \in \mathbb{F}_2^n$. Then for every polynomial $p \in \mathbb{F}_2[x_1, \dots, x_n]$ of degree at most $d$, $|\Pr[p(Y_1 + \dots + Y_d) = 1] - \Pr[p(U_n) = 1]| \le 8\, \varepsilon^{1/2^{d-1}}$, where $U_n$ is uniform on $\mathbb{F}_2^n$. Consequently there are explicit generators fooling degree-$d$ polynomials with error $\delta$ and seed length $O(d \log n + d\, 2^d \log(1/\delta))$.

## Expansion

The proof is by induction on $d$, following the analysis of Bogdanov and Viola. If $p$ has noticeable bias under $Y_1 + \dots + Y_d$, either $p$ is close to uniform on random shifts or one considers its directional derivative $p(x + h) - p(x)$, a polynomial of degree $d - 1$. Viola shows that the bias under the sum of $d$ distributions is bounded by the square root of the bias of the derivatives under the sum of $d - 1$ distributions, using Cauchy–Schwarz and the fact that one of the summands is an $\varepsilon$-biased shift.

Key unstated prerequisites needed before this node is ready for formalization:

- Small-bias distributions over $\mathbb{F}_2^n$.
- Directional derivatives of polynomials and Cauchy–Schwarz bounds on bias.

## Depends on

- [Small-bias distribution and generator](small-bias-distributions.md)

## Proof depends on

- [Small-bias distribution and generator](small-bias-distributions.md)

## Sources

- E. Viola, "The sum of d small-bias generators fools polynomials of degree d", Computational Complexity 18(2) (2009), 209–217, [doi:10.1007/s00037-009-0273-5](https://doi.org/10.1007/s00037-009-0273-5) (main theorem, stated in the abstract and Section 1).
