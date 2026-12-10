# Standard experiment and likelihood-ratio law

For a finite-parameter experiment $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_1, \dots, P_k\})$ with $k \ge 1$, the standard measure $\mu_{\mathcal{E}}$ is the pushforward of the uniform mixture $\bar{P} = \frac{1}{k}\sum_{i=1}^k P_i$ under the posterior-likelihood vector $x \mapsto (dP_i/d(k\bar{P}))_{i=1}^k$ into the unit simplex $\Delta_{k-1}$.

Let $\Theta = \{1, \dots, k\}$ with $k \ge 1$, and let $\mathcal{E} = (\mathcal{X}, \mathcal{A}, \{P_1, \dots, P_k\})$ be a statistical experiment. Set $m = \sum_{i=1}^k P_i$ and $\bar{P} = \frac{1}{k} m$, so $P_i \ll m$ for each $i$. Choose measurable Radon–Nikodym densities $f_i = dP_i / dm : \mathcal{X} \to [0, 1]$ normalized pointwise so that $\sum_{i=1}^k f_i(x) = 1$ for every $x \in \mathcal{X}$, defining a measurable map $f = (f_1, \dots, f_k) : \mathcal{X} \to \Delta_{k-1}$, where

$$
\Delta_{k-1} = \left\{ z = (z_1, \dots, z_k) \in [0, 1]^k : \sum_{i=1}^k z_i = 1 \right\}.
$$

The *standard measure* (or *likelihood-ratio / posterior-belief law under the uniform prior*) of $\mathcal{E}$ is the Borel probability measure $\mu_{\mathcal{E}} = \bar{P} \circ f^{-1}$ on $\Delta_{k-1}$ (equivalently $m_{\mathcal{E}} = m \circ f^{-1} = k\,\mu_{\mathcal{E}}$ of total mass $k$). Its barycenter is the uniform vector:

$$
\int_{\Delta_{k-1}} z_i\,\mu_{\mathcal{E}}(dz) = \frac{1}{k} \qquad \text{for every } i \in \{1, \dots, k\}.
$$

The *standard experiment* associated with $\mathcal{E}$ is $\tilde{\mathcal{E}} = (\Delta_{k-1}, \mathcal{B}(\Delta_{k-1}), \{\tilde{P}_1, \dots, \tilde{P}_k\})$ where $d\tilde{P}_i(z) = k z_i\,\mu_{\mathcal{E}}(dz)$; it is independent of the choice of versions $f_i$ and is the image of $\mathcal{E}$ under the minimal sufficient likelihood-ratio statistic $f$.

## Depends on

- [Statistical experiment and dominated experiment](../statistical-experiments-and-decision-risk/statistical-experiment.md)
- [Radon–Nikodym derivative as a ratio of densities](../../../../../MeasureTheory/absolute-continuity-densities/radon-nikodym-theorem/rn-deriv-eq-div-rn-deriv-add.md)

## Proof depends on

None.

## Sources

- D. Blackwell, "Equivalent comparisons of experiments", *Annals of Mathematical Statistics* 24(2) (1953), 265–272, Section 2, [DOI:10.1214/aoms/1177729032](https://doi.org/10.1214/aoms/1177729032).
- E. Torgersen, *Comparison of Statistical Experiments*, Cambridge University Press, 1991, Section 2.1 and Chapter 6, [DOI:10.1017/CBO9780511666353](https://doi.org/10.1017/CBO9780511666353).
- H. Strasser, *Mathematical Theory of Statistics*, Walter de Gruyter, 1985, Definition 52.1, [DOI:10.1515/9783110850826](https://doi.org/10.1515/9783110850826).
