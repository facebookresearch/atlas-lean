# Simes' inequality

For independent uniform p-values, the probability that some ordered p-value $p_{(i)}$ falls below $i\alpha/n$ is exactly $\alpha$, so the Simes global test is valid and uniformly more powerful than Bonferroni.

**Theorem (Simes).** Let $P_1, \dots, P_n$ be independent random variables, each uniformly distributed on $[0,1]$, with order statistics $P_{(1)} \le \dots \le P_{(n)}$, and let $0 \le \alpha \le 1$. Then

$$
\mathbb{P}\Bigl( \exists\, i \in \{1, \dots, n\} : P_{(i)} \le \frac{i\alpha}{n} \Bigr) = \alpha .
$$

More generally, if $(P_1, \dots, P_n)$ has a joint distribution that is multivariate totally positive of order two (MTP2) with uniform marginals, the probability is at most $\alpha$ (Sarkar).

## Expansion

The node needs: a proof by induction on $n$, conditioning on the largest p-value $P_{(n)}$: on $\{P_{(n)} \le \alpha\}$ the event occurs, and on $\{P_{(n)} = u > \alpha\}$ the remaining $n-1$ values are i.i.d. uniform on $[0, u]$, so after rescaling by $u$ the event becomes the Simes event for $n-1$ values at level $(n-1)\alpha/(nu) < 1$, which by induction has conditional probability $(n-1)\alpha/(nu)$. Integrating against the density $n u^{n-1}$ of $P_{(n)}$ gives $\alpha^n + (n-1)\alpha\int_\alpha^1 u^{n-2}\, du = \alpha^n + \alpha(1 - \alpha^{n-1}) = \alpha$. The MTP2 extension needs the FKG-type inequality for monotone events under MTP2 densities.

## Depends on

- [The Bonferroni procedure controls the FWER](../../hypothesis-testing/multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)

## Proof depends on

- [The Bonferroni procedure controls the FWER](../../hypothesis-testing/multiple-testing/bonferroni-correction/measure-bonferroni-familywise-error-le.md)

## Sources

- R. J. Simes, "An improved Bonferroni procedure for multiple tests of significance", *Biometrika*, 1986, Section 2, <https://doi.org/10.1093/biomet/73.3.751>.
- S. K. Sarkar, "Some probability inequalities for ordered MTP2 random variables: a proof of the Simes conjecture", *The Annals of Statistics*, 1998, Section 2, <https://doi.org/10.1214/aos/1028144846>.
