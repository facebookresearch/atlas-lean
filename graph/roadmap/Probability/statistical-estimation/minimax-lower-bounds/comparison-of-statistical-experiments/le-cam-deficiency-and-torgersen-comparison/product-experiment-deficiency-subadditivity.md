# Subadditivity and tensorization of Le Cam deficiency for product experiments

For independent product experiments $\bigotimes_{i=1}^n \mathcal{E}_i$ and $\bigotimes_{i=1}^n \mathcal{F}_i$ indexed by a common parameter set $\Theta$, one-sided deficiency is subadditive: $\delta\bigl(\bigotimes_{i=1}^n \mathcal{E}_i, \bigotimes_{i=1}^n \mathcal{F}_i\bigr) \le \sum_{i=1}^n \delta(\mathcal{E}_i, \mathcal{F}_i)$, and Blackwell dominance is preserved under independent products.

Let $n \ge 1$ and $\Theta$ be nonempty, and for each $i \in \{1, \dots, n\}$ let $\mathcal{E}_i = (\mathcal{X}_i, \mathcal{A}_i, \{P_{i,\theta} : \theta \in \Theta\})$ and $\mathcal{F}_i = (\mathcal{Y}_i, \mathcal{B}_i, \{Q_{i,\theta} : \theta \in \Theta\})$ be statistical experiments with each $\mathcal{E}_i$ dominated and each $(\mathcal{Y}_i, \mathcal{B}_i)$ a standard Borel space. Define the independent product experiments

$$
\bigotimes_{i=1}^n \mathcal{E}_i = \left(\prod_{i=1}^n \mathcal{X}_i,\; \bigotimes_{i=1}^n \mathcal{A}_i,\; \left\{\bigotimes_{i=1}^n P_{i,\theta} : \theta \in \Theta\right\}\right), \qquad \bigotimes_{i=1}^n \mathcal{F}_i = \left(\prod_{i=1}^n \mathcal{Y}_i,\; \bigotimes_{i=1}^n \mathcal{B}_i,\; \left\{\bigotimes_{i=1}^n Q_{i,\theta} : \theta \in \Theta\right\}\right).
$$

Then:

1. *Subadditivity of one-sided deficiency:*

$$
\delta\!\left(\bigotimes_{i=1}^n \mathcal{E}_i,\; \bigotimes_{i=1}^n \mathcal{F}_i\right) \le \sum_{i=1}^n \delta(\mathcal{E}_i, \mathcal{F}_i).
$$

If in addition each $\mathcal{F}_i$ is dominated and each $(\mathcal{X}_i, \mathcal{A}_i)$ is a standard Borel space, then the symmetric Le Cam distance also satisfies

$$
\Delta\!\left(\bigotimes_{i=1}^n \mathcal{E}_i,\; \bigotimes_{i=1}^n \mathcal{F}_i\right) \le \sum_{i=1}^n \Delta(\mathcal{E}_i, \mathcal{F}_i).
$$

2. *Tensorization of Blackwell order:* if $\mathcal{E}_i \succeq \mathcal{F}_i$ for every $i \in \{1, \dots, n\}$, then $\bigotimes_{i=1}^n \mathcal{E}_i \succeq \bigotimes_{i=1}^n \mathcal{F}_i$.

3. *Hellinger bound for common-space products:* if $\mathcal{X}_i = \mathcal{Y}_i$ and $\mathcal{A}_i = \mathcal{B}_i$ for all $i$, then the identity randomization gives the square-root Hellinger bound

$$
\Delta\!\left(\bigotimes_{i=1}^n \mathcal{E}_i,\; \bigotimes_{i=1}^n \mathcal{F}_i\right) \le 2 \sup_{\theta \in \Theta} \sqrt{2 \sum_{i=1}^n d_{\mathrm{Hell}}(P_{i,\theta}, Q_{i,\theta})^2}.
$$

## Proof sketch

For (1), fix $\eta > 0$. By realization of transitions by Markov kernels, for each $i$ there exists a Markov kernel $K_i : \mathcal{X}_i \times \mathcal{B}_i \to [0, 1]$ with $\sup_\theta \|K_i P_{i,\theta} - Q_{i,\theta}\|_1 \le \delta(\mathcal{E}_i, \mathcal{F}_i) + \eta/n$. The product Markov kernel $K = \bigotimes_{i=1}^n K_i$ maps $\bigotimes_{i=1}^n P_{i,\theta}$ to $\bigotimes_{i=1}^n (K_i P_{i,\theta})$. By the standard telescoping bound for total-variation norm of product measures,

$$
\left\|\bigotimes_{i=1}^n (K_i P_{i,\theta}) - \bigotimes_{i=1}^n Q_{i,\theta}\right\|_1 \le \sum_{i=1}^n \|K_i P_{i,\theta} - Q_{i,\theta}\|_1 \le \sum_{i=1}^n \delta(\mathcal{E}_i, \mathcal{F}_i) + \eta
$$

for every $\theta \in \Theta$. Taking $\sup_\theta$ and letting $\eta \downarrow 0$ yields the inequality for $\delta$; applying the same argument with the roles of $\mathcal{E}_i$ and $\mathcal{F}_i$ reversed (when each $\mathcal{F}_i$ is dominated and each $(\mathcal{X}_i, \mathcal{A}_i)$ is standard Borel) and taking the maximum yields the bound for $\Delta$. Item (2) is the case $\delta(\mathcal{E}_i, \mathcal{F}_i) = 0$. Item (3) evaluates the identity kernel and combines the $L^1$–Hellinger inequality $\|\mu - \nu\|_1 = 2\,d_{\mathrm{TV}}(\mu, \nu) \le 2\sqrt{2}\,d_{\mathrm{Hell}}(\mu, \nu)$ with Hellinger tensorization $d_{\mathrm{Hell}}\bigl(\bigotimes_i P_{i,\theta}, \bigotimes_i Q_{i,\theta}\bigr)^2 \le \sum_{i=1}^n d_{\mathrm{Hell}}(P_{i,\theta}, Q_{i,\theta})^2$.

## Depends on

- [Blackwell informativeness preorder](../blackwell-sherman-stein-randomization/blackwell-informativeness-preorder.md)
- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Le Cam pseudometric and experiment types](le-cam-pseudometric.md)
- [Hellinger distance](../../../../convergence-of-measures/distances-between-probability-measures/hellinger-distance/hellinger-dist.md)

## Proof depends on

- [One-sided Le Cam deficiency](le-cam-deficiency.md)
- [Realization of abstract transitions by Markov kernels](../statistical-experiments-and-decision-risk/transition-realization-by-markov-kernel.md)
- [Triangle inequality and pseudometric property of Le Cam distance](deficiency-triangle-inequality-and-pseudometric.md)
- [Tensorization of the Bhattacharyya coefficient and Hellinger bounds on product distances](../../../../../InformationTheory/information-inequalities/renyi-chi-square-and-hockey-stick-divergences/bhattacharyya-tensorization-and-hellinger-bounds.md)
- [Total variation norm is twice the supremum over events](../../../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/tv-dist-eq-two-mul-total-variation-dist.md)

## Sources

- L. Le Cam, *Asymptotic Methods in Statistical Decision Theory*, Springer, 1986, Chapter 2 and Chapter 4, [DOI:10.1007/978-1-4612-4946-7](https://doi.org/10.1007/978-1-4612-4946-7).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Theorem 6.2.21, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- A. W. van der Vaart, "The statistical work of Lucien Le Cam", *Annals of Statistics* 30(3) (2002), 631–682, Section 3, [DOI:10.1214/aos/1028674836](https://doi.org/10.1214/aos/1028674836).
