# Empirical Bernstein inequality of Maurer and Pontil

Let $n \ge 2$ be an integer, let $\delta \in (0, 1]$, and let $Z, Z_1, \dots, Z_n$ be independent, identically distributed real random variables with values in $[0, 1]$. Let

$$
\bar Z = \frac{1}{n} \sum_{i=1}^n Z_i \qquad\text{and}\qquad \hat V_n = \frac{1}{n} \sum_{i=1}^n \big(Z_i - \bar Z\big)^2
$$

be the empirical mean and the empirical variance of $Z_1, \dots, Z_n$. Then, with $\log$ the natural logarithm,

$$
\mathbb{P}\left[\mathbb{E}[Z] - \bar Z > \sqrt{\frac{2 \hat V_n \log(2/\delta)}{n - 1}} + \frac{7 \log(2/\delta)}{3(n - 1)}\right] \le \delta .
$$

The source states it for every $\delta > 0$; this page takes $\delta \le 1$, which keeps $\log(2/\delta) > 0$ under the square root.

## Depends on

- [Probability measure](../../foundations/probability-measures/is-probability-measure.md)
- [Independence of σ-fields, random variables and events](../../foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Expected value of a random variable](../../foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Bernstein's inequality](bernstein-inequality.md)
- A lower tail bound for the sample variance of independent variables in $[0, 1]$.

## Expansion

Maurer and Pontil combine Bennett's inequality for the mean, which involves the true variance, with a bound, holding with probability at least $1 - \delta/2$, of the true standard deviation by the empirical one plus a term of order $\sqrt{\log(2/\delta)/(n - 1)}$, obtained from the self-bounding property of the sample variance; a union bound over the two events gives the inequality.

## Sources

- Z. Zhang, Y. Chen, J. D. Lee and S. S. Du, "Settling the Sample Complexity of Online Reinforcement Learning", arXiv:2307.13586v4, the version read: Appendix A, Lemma 19 (p. 23), stated there after Theorem 4 of A. Maurer and M. Pontil, "Empirical Bernstein bounds and sample variance penalization", COLT 2009. [arXiv](https://arxiv.org/abs/2307.13586v4)
