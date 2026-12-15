# Talagrand–Chen Parisi formula in Crisanti–Sommers form

The infinite-volume quenched free energy of any mixed spherical $p$-spin model equals the infimum of the Crisanti–Sommers variational functional over all admissible overlap measures on $[0, 1]$, proved via Guerra's spherical interpolation and the Aizenman–Sims–Starr cavity scheme.

Let $\xi(t) = \sum_{p = 2}^{\infty} \beta_p^2 t^p$ be a spherical spin-glass mixture with $\beta_p \ge 0$ and $\sum_{p \ge 2} 2^p \beta_p^2 < \infty$, let $h \in \mathbb{R}$, and let $H_N(\sigma)$ be the mixed spherical spin-glass Hamiltonian on $S^{N-1}(\sqrt{N})$ with $\mathbb{E}[H_N(\sigma) H_N(\sigma')] = N \xi(\langle \sigma, \sigma'\rangle / N)$. Let $\sigma_N$ denote the uniform probability measure on $S^{N-1}(\sqrt{N})$, and define the quenched free energy

$$
F_N(\xi, h) := \frac{1}{N} \mathbb{E}\log \int_{S^{N-1}(\sqrt{N})} \exp\Bigl(H_N(\sigma) + h \sum_{i = 1}^{N} \sigma_i\Bigr)\, d\sigma_N(\sigma).
$$

**Theorem (Talagrand, 2006, Theorem 1.1; Chen, 2013, Theorem 1, with Talagrand, 2006, Theorem 4.1).** For every even mixture $\xi$ and every external field $h \in \mathbb{R}$ (Talagrand, 2006), and for every mixture $\xi$ with $h = 0$ (Chen, 2013, Theorem 1, in Parisi form, with the Crisanti–Sommers representation of Talagrand, 2006, Theorem 4.1), the thermodynamic limit of $F_N(\xi, h)$ exists and equals the infimum of the Crisanti–Sommers spherical Parisi functional over admissible probability measures $\mathcal{M}_0([0, 1])$:

$$
\lim_{N \to \infty} F_N(\xi, h) = \inf_{\mu \in \mathcal{M}_0([0, 1])}\, \mathcal{P}_{\mathrm{CS}}(\mu).
$$

## Depends on

- [Crisanti–Sommers variational functional for mixed spherical spin glasses](crisanti-sommers-spherical-parisi-functional.md): Crisanti–Sommers spherical Parisi functional $\mathcal{P}_{\mathrm{CS}}(\mu)$

## Proof depends on

- [Parisi formula for general mixed p-spin spherical models](spherical-parisi-formula-for-general-mixed-p-spin-models.md): the formula in Parisi form for every mixture with $h = 0$
- [Guerra's replica-symmetry-breaking bound for spherical mixed p-spin models](guerra-bound-for-spherical-mixed-p-spin-models.md): the upper bound
- [Bolthausen–Sznitman invariance of Ruelle probability cascades](ruelle-cascade-bolthausen-sznitman-invariance.md): Bolthausen–Sznitman Gaussian integration over the spherical constraint
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): Gaussian concentration of $N^{-1} \log Z_N$ around its expectation

## Background

- [Aizenman–Sims–Starr extended variational cavity principle](aizenman-sims-starr-extended-variational-principle.md): the Ising form of the cavity lower bound, whose spherical form is [the spherical Aizenman–Sims–Starr scheme](spherical-aizenman-sims-starr-scheme.md)
- [Talagrand's positivity principle for spin-glass overlaps](talagrand-positivity-principle.md): nonnegativity of asymptotic overlaps, used in Guerra's bound for general mixtures

## Expansion

Break into: (1) the Crisanti–Sommers representation of the spherical Parisi formula, the equality of $\inf_x \mathcal P(x)$ and $\inf_\mu \mathcal P_{\mathrm{CS}}(\mu)$ (Talagrand 2006, Theorem 4.1, cited in Chen §1); (2) for even mixtures with an external field $h$, Talagrand's proof (Talagrand 2006), which starts from Guerra's replica-symmetry-breaking interpolation in spherical models (Talagrand 2006, Section 3, cited in Chen §3).

## Sources

- M. Talagrand, "Free energy of the spherical mean field model", *Probability Theory and Related Fields* 134 (2006), 339–382, Theorem 1.1, [doi:10.1007/s00440-005-0433-8](https://doi.org/10.1007/s00440-005-0433-8).
- W.-K. Chen, "The Aizenman–Sims–Starr scheme and Parisi formula for mixed $p$-spin spherical models", *Electronic Journal of Probability* 18 (2013), no. 94, 1–14, Theorem 1, [doi:10.1214/EJP.v18-2580](https://doi.org/10.1214/EJP.v18-2580); numbering of arXiv:1204.5115v1 ([arXiv](https://arxiv.org/abs/1204.5115v1)), whose §1 cites Talagrand 2006, Theorem 4.1, for the Crisanti–Sommers representation.
