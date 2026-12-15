# Composite log-likelihood

Let $Y$ be an $m$-dimensional random vector with probability density function $f(y; \theta)$, where the unknown parameter $\theta$ lies in a set $\Theta \subseteq \mathbb{R}^p$. Let $\{A_1, \dots, A_K\}$ be a set of marginal or conditional events with associated likelihoods $L_k(\theta; y) \propto f(y \in A_k; \theta)$. Let $w_1, \dots, w_K \ge 0$ be weights. The *composite likelihood* is the weighted product

$$L_C(\theta; y) = \prod_{k=1}^{K} L_k(\theta; y)^{w_k},$$

and the *composite log-likelihood* is its logarithm

$$c\ell(\theta; y) = \sum_{k=1}^{K} w_k\, \ell_k(\theta; y), \qquad \ell_k(\theta; y) = \log L_k(\theta; y).$$

The page assumes that every $L_k(\theta; y)$ is positive, so that every $\ell_k(\theta; y)$ is a real number. For $n$ independent and identically distributed observations $y_1, \dots, y_n$ from $f(y; \theta)$, with $y = (y_1, \dots, y_n)$, the composite likelihood and the composite log-likelihood of the sample are

$$L_C(\theta; y) = \prod_{i=1}^{n} L_C(\theta; y_i), \qquad c\ell(\theta; y) = \sum_{i=1}^{n} c\ell(\theta; y_i).$$

## Depends on

- [Probability density function of a random variable](../../distributions/distribution-functions/probability-density-functions/pdf.md)
- [Cond Density](../../distributions/distribution-functions/probability-density-functions/cond-density.md)
- [Independence of σ-fields, random variables and events](../../foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- C. Varin, N. Reid and D. Firth, "An overview of composite likelihood methods", *Statistica Sinica* 21 (2011), 5–42, <https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf>, Section 2.1 (p. 6, the composite likelihood), Section 2.2 (p. 8, the composite log-likelihood) and Section 2.3 (p. 9, the composite likelihood of $n$ independent and identically distributed observations).
