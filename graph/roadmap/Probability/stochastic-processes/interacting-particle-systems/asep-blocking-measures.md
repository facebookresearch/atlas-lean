# Extremal invariant measures of one-dimensional ASEP

Besides the product Bernoulli measures, one-dimensional asymmetric simple exclusion has a countable family of reversible blocking measures.

Consider the simple exclusion process on $\mathbb{Z}$ with asymmetry parameters $p, q \ge 0$ ($p + q = 1$). For $p > q$, the extremal invariant measures of 1D ASEP consist of the translation-invariant product Bernoulli measures $\{\nu_\rho : \rho \in [0, 1]\}$ together with the countable family of reversible **blocking measures** $\{\mu^{(n)} : n \in \mathbb{Z}\}$ supported on configurations with finite conserved charge

$$
H(\eta) = \sum_{x < 0} \eta(x) - \sum_{x \ge 0} \bigl(1 - \eta(x)\bigr) = n.
$$

When $q > 0$, if $\nu$ is the reversible product measure with marginals $\nu(\eta(x) = 1) = (1 + (q/p)^x)^{-1}$, then $\mu^{(n)} = \nu(\cdot \mid H = n)$; when $q = 0$ (TASEP), $\mu^{(n)}$ is the Dirac mass on the shifted step configuration $\mathbf{1}_{\{x \ge -n\}}$.

## Depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)

## Proof depends on

- [Simple exclusion process (SSEP, ASEP, and TASEP)](asymmetric-simple-exclusion-process-definition.md)
- [Harris graphical construction of interacting particle systems](harris-graphical-construction-of-ips.md)

## Sources

- T. M. Liggett, *Interacting Particle Systems*, Classics in Mathematics, Springer (2005), [Springer](https://link.springer.com/book/10.1007/b138374), Chapter VIII, Theorem 3.19.
- T. M. Liggett, *Coupling the simple exclusion process*, Ann. Probab. 4 (1976), 339–356, [Project Euclid](https://doi.org/10.1214/aop/1176996084).
