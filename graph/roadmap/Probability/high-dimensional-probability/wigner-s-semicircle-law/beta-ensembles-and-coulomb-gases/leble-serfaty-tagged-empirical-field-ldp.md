# Leblé–Serfaty large deviation principle for tagged empirical fields

Fix the [Leblé–Serfaty confinement hypotheses](leble-serfaty-admissible-confinement.md) (H1)–(H5). The interaction is $-\log|x|$ in dimensions one or two, or $|x|^{-s}$ with $0<s<d$ and $s\ge d-2$; this includes the Coulomb case $s=d-2$ in $d\ge3$. Fix $\beta>0$. Let $\mathbb P_{N,\beta}$ be the canonical Gibbs law with inverse-temperature factor $\frac\beta2 N^{-s/d}$ multiplying the Hamiltonian, with $s=0$ for the logarithmic cases. Let $\mu_V$ be the equilibrium probability measure, $\Sigma$ its support, and let $\bar{\mathfrak P}_{N,\beta}$ be the pushforward of the Gibbs law by $\overline{\operatorname{Emp}}_N$. The tagged field uses the microscopic scale $N^{1/d}$ and first marginal $dx/|\Sigma|$.

On $\mathcal P(\Sigma\times\operatorname{Config})$ with the weak topology (and the vague topology on $\operatorname{Config}$), define

$$
F_\beta^{\mu_V}(\bar P)=\frac\beta2\overline{\mathbb W}(\bar P,\mu_V)
+\overline{\operatorname{ent}}[\bar P\mid\Pi^1],
$$

using the tagged renormalized energy and the tagged specific relative entropy relative to the unit-intensity Poisson law. These are extended-real costs, with the energy and entropy averaged by integration against $dx$ over the tags. The sequence of laws $\bar{\mathfrak P}_{N,\beta}$ satisfies a large deviation principle at speed $N$ with good rate function $F_\beta^{\mu_V}-\inf F_\beta^{\mu_V}$. In particular the laws concentrate on the set of minimizers, without asserting uniqueness of a minimizer or a limit for the configuration at a fixed tag.

## Depends on

- [Large deviation principle at speed $a_N$](../../../large-deviations/large-deviation-principle/satisfies-ldpat-speed.md)
- [Confinement hypotheses for the Leblé–Serfaty empirical-field principle](leble-serfaty-admissible-confinement.md)
- [Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases](d-dimensional-coulomb-and-riesz-gas-gibbs-measure.md)
- [Sandier–Serfaty electric energy splitting and jellium renormalized energy](electric-energy-splitting-and-renormalized-energy.md)
- [Tagged empirical field and specific relative entropy of point processes](tagged-empirical-field-and-specific-relative-entropy.md)

## Proof depends on

- [Microscopic energy lower limit and the tagged-field Gibbs upper bound](leble-serfaty-energy-liminf-and-gibbs-upper-bound.md)
- [Enough low-energy configurations near a tagged empirical field](leble-serfaty-low-energy-reference-lower-bound.md)
- [Lower bounds and the support conditioning for the Leblé–Serfaty reference law](leble-serfaty-reference-field-large-deviations.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. **210** (2017), 645–757, [DOI 10.1007/s00222-017-0738-0](https://doi.org/10.1007/s00222-017-0738-0), read in the [authors’ final version, arXiv:1502.02970v3](https://arxiv.org/pdf/1502.02970v3), §§1.3–1.4, equations (1.5)–(1.8) and Theorem 1 (pp. 3–4), §§2.6–2.8 for topology and normalization, and §4.2 (pp. 25–26).
