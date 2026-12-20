# Next-order free energy expansion for log, Coulomb, and Riesz gases

As a corollary of the Leblé–Serfaty large deviation principle, the logarithm of the partition function $\log Z_{N,\beta}$ of a logarithmic, Coulomb, or Riesz gas admits an exact next-order expansion down to $o(N)$ separating the mean-field energy, any logarithmic self-energy term, and the microscopic free energy plus density entropy.

Under the regularity hypotheses (H1)–(H5) of the Leblé–Serfaty large deviation principle for a canonical Gibbs measure $\mathbb{P}_{N,\beta}$ at inverse temperature $\beta > 0$ with equilibrium measure $\mu_V$ supported on $\Sigma$:

1. **Logarithmic and 2D Coulomb cases ($d \in \{1, 2\}$, $g(x) = -\log|x|$):** As $N \to \infty$,

    $$
    \log Z_{N,\beta} = -\frac{\beta}{2} N^2 \mathcal{I}_V(\mu_V) + \frac{\beta}{2d} N \log N - N \min \overline{\mathcal{F}}_\beta^{\mu_V} + N(|\Sigma| - 1) + o(N).
    $$

    Using the exact scale-covariance of the logarithmic interaction, the order-$N$ term factors cleanly into a universal constant $C(\beta, d)$ independent of $V$ and the differential entropy of $\mu_V$:

    $$
    \log Z_{N,\beta} = -\frac{\beta}{2} N^2 \mathcal{I}_V(\mu_V) + \frac{\beta}{2d} N \log N - N\, C(\beta, d) - N\!\left(1 - \frac{\beta}{2d}\right) \int_\Sigma \mu_V(x) \log \mu_V(x)\, dx + o(N).
    $$

    In particular, for the two-dimensional Coulomb gas ($d = 2$), the $N\log N$ coefficient is $\frac{\beta}{4}$ and the entropy prefactor is $1 - \frac{\beta}{4}$ (vanishing at $\beta = 2$ when $d = 1$ (GUE) and at $\beta = 4$ when $d = 2$, while equaling $1/2$ at the 2D Ginibre value $\beta = 2$, $d = 2$).

2. **Riesz and higher-dimensional Coulomb cases ($d \ge 1$, $\max(0, d - 2) \le s < d$, $s > 0$):** As $N \to \infty$,

    $$
    \log Z_{N,\beta} = -\frac{\beta}{2} N^{2 - s/d} \mathcal{I}_V(\mu_V) - N \int_\Sigma \mu_V(x) \min \mathcal{F}_{\beta \mu_V(x)^{s/d}}^{1}\, dx - N \int_\Sigma \mu_V(x) \log \mu_V(x)\, dx + o(N),
    $$

    where $\min \mathcal{F}_{\tilde{\beta}}^{1}$ is the jellium minimal free energy per unit volume at effective inverse temperature $\tilde{\beta} = \beta \mu_V(x)^{s/d}$.

## Depends on

- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)
- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- [Leblé–Serfaty large deviation principle for tagged empirical fields](leble-serfaty-tagged-empirical-field-ldp.md)

## Expansion

Decompose the free-energy expansion into two steps following Leblé–Serfaty (2017), Section 1.4 and Section 4:

1. **Thermodynamic limit from the LDP:** apply Varadhan's lemma (with the total-mass normalization $Z_{N,\beta}$) to the speed-$N$ LDP for $\overline{\mathfrak{P}}_{N,\beta}$ to identify $\lim_{N \to \infty} N^{-1}\bigl(\log Z_{N,\beta} + \frac{\beta}{2} N^2 \mathcal{I}_V(\mu_V) - \frac{\beta}{2d} N \log N\bigr) = -\min \overline{\mathcal{F}}_\beta^{\mu_V} + |\Sigma| - 1$.
2. **Exact scaling decoupling:** rescale stationary configurations of density $\rho = \mu_V(x)$ to unit density via $y \mapsto \rho^{1/d} y$, transforming $\operatorname{ent}[P^\rho \mid \mathbf{\Pi}^1]$ and $\mathbb{W}(P^\rho, \rho)$ to extract the explicit $\int_\Sigma \mu_V \log \mu_V$ term and isolate the $V$-independent constant $C(\beta, d)$ in the logarithmic cases.

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. 210 (2017), no. 3, 645–757, [DOI](https://doi.org/10.1007/s00222-017-0738-0), Section 1.4, Corollary 1.1, equations (1.9)–(1.11).
