# Composite score function

Let $c\ell(\theta; y) = \sum_{k=1}^{K} w_k\, \ell_k(\theta; y)$ be the [composite log-likelihood](composite-log-likelihood.md) of a random vector $Y$ with density $f(y; \theta)$, $\theta \in \Theta \subseteq \mathbb{R}^p$. The page assumes that $\Theta$ is open and that $\theta \mapsto \ell_k(\theta; y)$ is differentiable on $\Theta$ for every $k$ and every $y$. The *composite score function* is the gradient of the composite log-likelihood in $\theta$,

$$u(\theta; y) = \nabla_\theta\, c\ell(\theta; y) = \sum_{k=1}^{K} w_k\, \nabla_\theta \ell_k(\theta; y),$$

a linear combination of the scores $\nabla_\theta \ell_k(\theta; y)$ of the component log-likelihoods.

## Depends on

- [Composite log-likelihood](composite-log-likelihood.md)
- [Fréchet derivative at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Sources

- C. Varin, N. Reid and D. Firth, "An overview of composite likelihood methods", *Statistica Sinica* 21 (2011), 5–42, <https://www3.stat.sinica.edu.tw/sstest/oldpdf/A21n11.pdf>, Section 2.2 (p. 8).
