# Unbiased normalizing-constant estimation via coupled MCMC

Combining Russian-roulette randomized truncation of the geometric series for $1/Z$ with unbiased coupled MCMC yields unbiased estimators of intractable reciprocal normalizing constants $1/Z$ under a contraction scale bound.

Let $Z > 0$ be an unknown normalizing constant, and suppose we can generate independent unbiased estimators $\widehat{Z}_1, \widehat{Z}_2, \dots$ of $Z$ satisfying $\mathbb{E}[\widehat{Z}_j] = Z$ together with a known scale constant $M > Z / 2$ (typically $M \ge Z$, so $0 < Z < 2M$) such that $\mathbb{E}[|1 - \widehat{Z}_1 / M|] < 1$. Writing

$$
\frac{1}{Z} = \frac{1}{M} \sum_{n=0}^\infty \left(1 - \frac{Z}{M}\right)^n
$$

and letting $N$ be an independent $\mathbb{N}$-valued random truncation time with $\mathbb{P}(N \ge n) > 0$ for all $n \ge 0$, the **Russian-roulette reciprocal normalizing-constant estimator**

$$
\widehat{Z^{-1}} := \frac{1}{M} \sum_{n=0}^{N} \frac{\prod_{j=1}^n (1 - \widehat{Z}_j / M)}{\mathbb{P}(N \ge n)}
$$

(with empty product $1$ at $n = 0$) satisfies $\mathbb{E}[\widehat{Z^{-1}}] = 1/Z$ because $\sum_{n=0}^\infty (\mathbb{E}[|1 - \widehat{Z}_1 / M|])^n < \infty$.

## Depends on

- [Unbiasedness and finite variance of the Glynn–Rhee estimator](../glynn-rhee-and-coupled-telescoping/glynn-rhee-unbiasedness-and-finite-variance.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)

## Proof depends on

- [Unbiasedness and finite variance of the Glynn–Rhee estimator](../glynn-rhee-and-coupled-telescoping/glynn-rhee-unbiasedness-and-finite-variance.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)

## Expansion

Decompose into: (a) Fubini/Tonelli justification of Russian-roulette unbiasedness for $\widehat{Z^{-1}}$ under $\mathbb{E}[|1 - \widehat{Z}_1 / M|] < 1$ and finite variance via the Glynn–Rhee second-moment criterion; (b) sign-handling and variance control for signed reciprocal estimates (Lyne et al. 2015, §4); and (c) unbiased pseudo-marginal MCMC using coupled chains for doubly intractable targets (Middleton et al. 2020, §2).

## Sources

- A.-M. Lyne, M. Girolami, Y. Atchadé, H. Strathmann, and D. Simpson, *On Russian roulette estimates for Bayesian inference with doubly-intractable likelihoods*, Statistical Science 30(4) (2015), 443–467, §4 (Eqs. (4.1)–(4.2)), [DOI:10.1214/15-STS523](https://doi.org/10.1214/15-STS523).
- L. Middleton, G. Deligiannidis, A. Doucet, and P. E. Jacob, *Unbiased Markov chain Monte Carlo for intractable target distributions*, Electronic Journal of Statistics 14(2) (2020), 2842–2891, §2, [DOI:10.1214/20-EJS1736](https://doi.org/10.1214/20-EJS1736).
