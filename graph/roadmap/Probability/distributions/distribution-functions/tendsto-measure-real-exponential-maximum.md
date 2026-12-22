# Gumbel limit of exponential sample maxima

Let $X_1,X_2,\ldots$ be mutually independent
exponential random variables with common rate $\lambda>0$. For each positive integer $n$, write
$M_n=\max_{1\le i\le n}X_i$. For every real $x$ the probability that
$\lambda M_n-\log n\le x$ tends to $\exp(-\exp(-x))$ as $n\to\infty$.

## Sources

- QRM Tutorial, *Extreme value theory*, [§5.1.1, Example 5.4](https://raw.githubusercontent.com/qrmtutorial/qrm/7ef6cf15b9f19775dfc1f58fb16d955cb4673de0/slides/qrm_05.pdf#page=8).
- R. A. Davis, *Extreme Value Theory in Time Series Analysis*, Strasbourg (2008), [slide 7, example 2](https://irma.math.unistra.fr/~guillou/meeting/Davis1.pdf#page=4), for unit rate.
