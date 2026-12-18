# Exponential moment of the empirical Bernoulli relative entropy

For $n\ge1$ independent
Bernoulli observations of common parameter $p$, write $\hat p$ for their empirical mean. Then
$E[\exp(n\,\mathrm{kl}(\hat p\Vert p))]\le n+1$. For $0\lt p<1$ the expectation is exactly
$\sum_{k=0}^n\binom nk(k/n)^k(1-k/n)^{n-k}$, independent of $p$; for $p=0$ or $p=1$ it is
one. The divergence is in nats and may be infinite on outcomes of probability zero.

## Sources

- Seeger, *PAC-Bayesian Generalisation Error Bounds for Gaussian Process Classification*, [Appendix A, computation before (21), p. 264](https://www.jmlr.org/papers/volume3/seeger02a/seeger02a.pdf#page=32), for the binomial sum and the bound. The degenerate parameters $p=0$ and $p=1$ are not covered by the source and are proved here.
