# Tagged empirical field and specific relative entropy of point processes

The tagged empirical field $\overline{\operatorname{Emp}}_N(\vec{X}_N)$ records the locally centered microscopic point configuration around each macroscopic point $x \in \Sigma$, while the specific relative entropy $\overline{\operatorname{ent}}[P \mid \mathbf{\Pi}^1]$ measures the per-volume Kullback–Leibler divergence of a stationary point process from the unit-intensity Poisson point process.

Let $\Sigma \subset \mathbb{R}^d$ ($d \ge 1$) be a compact set with positive finite Lebesgue measure $|\Sigma| \in (0, \infty)$, and let $\operatorname{Config}$ denote the space of locally finite point configurations on $\mathbb{R}^d$ endowed with the vague topology, with spatial translation $(\theta_y \cdot \mathcal{C})(A) := \mathcal{C}(A + y)$ for $y \in \mathbb{R}^d$.

1. **Tagged empirical field:** For an $N$-particle configuration $\vec{X}_N = (x_1, \dots, x_N) \in (\mathbb{R}^d)^N$, form the blown-up microscopic configuration $\vec{X}'_N := \sum_{i=1}^N \delta_{N^{1/d} x_i} \in \operatorname{Config}$. The **tagged empirical field** is the probability measure on $\Sigma \times \operatorname{Config}$ defined by

    $$
    \overline{\operatorname{Emp}}_N(\vec{X}_N) := \frac{1}{|\Sigma|} \int_\Sigma \delta_{\bigl(x,\; \theta_{N^{1/d} x} \cdot \vec{X}'_N\bigr)}\, dx \in \mathcal{P}(\Sigma \times \operatorname{Config}).
    $$

2. **Specific relative entropy:** Let $\mathbf{\Pi}^1$ denote the law of the homogeneous Poisson point process of intensity $1$ on $\mathbb{R}^d$. For any translation-invariant probability measure $P \in \mathcal{P}_s(\operatorname{Config})$, its **specific relative entropy** with respect to $\mathbf{\Pi}^1$ is the limit

    $$
    \operatorname{ent}[P \mid \mathbf{\Pi}^1] := \lim_{R \to \infty} \frac{1}{R^d} \operatorname{Ent}\bigl(P_{\Lambda_R} \mid \mathbf{\Pi}^1_{\Lambda_R}\bigr) \in [0, \infty],
    $$

    where $\Lambda_R := [-R/2, R/2]^d$ and $\operatorname{Ent}(\nu \mid \mu) = \int \log\frac{d\nu}{d\mu}\, d\nu$ (or $+\infty$ if $\nu \not\ll \mu$) denotes ordinary relative entropy of the restrictions to $\Lambda_R$. For a tagged point process $\bar{P} \in \mathcal{P}(\Sigma \times \operatorname{Config})$ whose first marginal is normalized Lebesgue measure on $\Sigma$ and whose disintegrations $\bar{P}^x$ are stationary for almost every $x \in \Sigma$, the **tagged specific relative entropy** is $\overline{\operatorname{ent}}[\bar{P} \mid \mathbf{\Pi}^1] := \int_\Sigma \operatorname{ent}[\bar{P}^x \mid \mathbf{\Pi}^1]\, dx$.

## Depends on

- [Poisson point process with finite intensity](../../../../point-processes/poisson-point-processes/poisson-point-process.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)

## Proof depends on

- [Poisson point process with finite intensity](../../../../point-processes/poisson-point-processes/poisson-point-process.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. 210 (2017), no. 3, 645–757, [DOI](https://doi.org/10.1007/s00222-017-0738-0), Section 1.3, equation (1.6) and Section 2.8.
- H.-O. Georgii and H. Zessin, *Large deviations and the maximum entropy principle for marked point random fields*, Probab. Theory Related Fields 96 (1993), no. 2, 177–204, [DOI](https://doi.org/10.1007/BF01192132), Section 2.
