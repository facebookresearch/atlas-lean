# Profile likelihood ratio for a Gaussian mean change

Let $x_1,\ldots,x_n$ be real observations, $n\ge2$, in an independent Gaussian model with known common variance $\sigma^2>0$. Let $f_m$ be the $N(m,\sigma^2)$ density and $S_j=\sum_{i=1}^j x_i$. For a proposed split after observation $k$, $1\le k<n$, define the likelihood ratio in the null-over-alternative convention:

$$
\Lambda_k=\frac{\sup_{m\in\mathbb R}\prod_{i=1}^n f_m(x_i)}
{\sup_{u,v\in\mathbb R}\left(\prod_{i=1}^k f_u(x_i)\right)\left(\prod_{i=k+1}^n f_v(x_i)\right)}.
$$

Then

$$
-2\log\Lambda_k
=\frac{k(n-k)}{n\sigma^2}\left(\frac{S_k}{k}-\frac{S_n-S_k}{n-k}\right)^2
=\frac{(S_k-(k/n)S_n)^2}{\sigma^2 k(n-k)/n}.
$$

For an unknown split the statistic is $\max_{1\le k<n}(-2\log\Lambda_k)$.

## Depends on

- [Normal location family with fixed variance](../../likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/gaussian-mean-family.md)
- [Likelihood of an iid sample](../../likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/iid-likelihood.md)

## Proof depends on

- [The sample mean maximizes the normal likelihood with known variance](../../likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/sample-mean-is-the-normal-mean-mle.md)

## Sources

- M. Csörgő, B. Szyszkowicz and Q. Wang, [*Change in the Mean in the Domain of Attraction of the Normal Law*](https://www.ajs.or.at/index.php/ajs/article/view/vol35%2C%20no2%263%20-%201), Austrian Journal of Statistics 35 (2006), 93–103, §2, (5)–(7) and the paragraph after (7), pp. 97–98 (known variance).
