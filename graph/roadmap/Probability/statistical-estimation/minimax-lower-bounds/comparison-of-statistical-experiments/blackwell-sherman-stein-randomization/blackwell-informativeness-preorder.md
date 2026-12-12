# Blackwell informativeness preorder

The Blackwell informativeness preorder $\mathcal{E} \succeq \mathcal{F}$ compares statistical experiments on a common parameter set $\Theta$ by requiring that every risk function attainable in $\mathcal{F}$ under any finite decision problem and bounded loss is matched or improved pointwise by a randomized rule in $\mathcal{E}$.

Let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_\theta : \theta \in \Theta\})$ and $\mathcal{F} = (\mathcal{Y}, \mathcal{B}, \{Q_\theta : \theta \in \Theta\})$ be statistical experiments with a common nonempty parameter set $\Theta$. We write $\mathcal{E} \succeq \mathcal{F}$ (and say $\mathcal{E}$ is *at least as informative as* $\mathcal{F}$, or *Blackwell dominates* $\mathcal{F}$) if for every finite nonempty decision space $D$ (equipped with $2^D$), every bounded loss function $W : \Theta \times D \to [0, 1]$, and every randomized decision rule $\sigma$ in $\mathcal{F}$, there exists a randomized decision rule $\rho$ in $\mathcal{E}$ such that

$$
R(\theta, \rho) \le R(\theta, \sigma) \qquad \text{for every } \theta \in \Theta.
$$

Two experiments $\mathcal{E}$ and $\mathcal{F}$ are *Blackwell equivalent* (or *statistically equivalent*), written $\mathcal{E} \sim \mathcal{F}$, if both $\mathcal{E} \succeq \mathcal{F}$ and $\mathcal{F} \succeq \mathcal{E}$ hold. The relation $\succeq$ is reflexive and transitive on experiments with fixed $\Theta$, hence a preorder whose quotient by $\sim$ is a partial order.

## Depends on

- [Statistical experiment and dominated experiment](../statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Randomized decision rule, Bayes risk, and minimax risk](../statistical-experiments-and-decision-risk/randomized-decision-rule-and-risk.md)

## Proof depends on

None.

## Sources

- D. Blackwell, "Comparison of experiments", *Proceedings of the Second Berkeley Symposium on Mathematical Statistics and Probability*, University of California Press, 1951, 93–102, [Project Euclid](https://projecteuclid.org/ebooks/berkeley-symposium-on-mathematical-statistics-and-probability/Proceedings-of-the-Second-Berkeley-Symposium-on-Mathematical-Statistics-and-Probability/chapter/Comparison-of-Experiments/bsmsp/1200500222).
- D. Blackwell, "Equivalent comparisons of experiments", *Annals of Mathematical Statistics* 24(2) (1953), 265–272, [DOI:10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 6.2, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
