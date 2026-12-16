# Gaussian concentration for lattice Gibbs fields under Dobrushin uniqueness

For any infinite-volume lattice Gibbs field whose interdependence matrix satisfies Dobrushin's uniqueness condition $\alpha < 1$ and the transpose row-sum bound $\alpha^* < 1$, every local observable obeys a Gaussian concentration inequality with variance factor $(1 - \sqrt{\alpha \alpha^*})^{-2} \sum_i \delta_i(f)^2$.

Let $\mu$ be a Gibbs measure on $\mathcal{X}^{\mathbb{Z}^d}$ consistent with a single-site specification $(\gamma_i)_{i \in \mathbb{Z}^d}$ whose **Dobrushin interdependence matrix**

$$
C_{ij} = \sup\bigl\{d_{\mathrm{TV}}\bigl(\gamma_i(\cdot \mid \eta),\ \gamma_i(\cdot \mid \zeta)\bigr) : \eta_k = \zeta_k \text{ for all } k \neq j\bigr\} \qquad (i, j \in \mathbb{Z}^d)
$$

satisfies **Dobrushin's uniqueness condition** $\alpha < 1$ together with the transpose-sum condition $\alpha^* < 1$, where

$$
\alpha = \sup_{i \in \mathbb{Z}^d} \sum_{j \in \mathbb{Z}^d} C_{ij} < 1, \qquad \alpha^* = \sup_{j \in \mathbb{Z}^d} \sum_{i \in \mathbb{Z}^d} C_{ij} < 1
$$

(automatically equal, $\alpha = \alpha^*$, for translation-invariant specifications). By Dobrushin's comparison theorem (Külske 2003; Chazottes–Collet–Külske–Redig 2007), the Neumann series $D_{\mathrm{Dob}} = \sum_{k=0}^{\infty} C^k = (I - C)^{-1}$ entrywise dominates a coupling matrix of $\mu$ on every finite volume $\Lambda \subset \mathbb{Z}^d$, with $\ell^2$-operator norm $\|D_{\mathrm{Dob}}\|_2 \le (1 - \sqrt{\alpha \alpha^*})^{-1}$ by Schur's test. Consequently, for every measurable local observable $f : \mathcal{X}^{\Lambda} \to \mathbb{R}$ with $0 < \sum_{i \in \Lambda} \delta_i(f)^2 < \infty$ and every $t \ge 0$,

$$
\mu\bigl(f - \mathbb{E}_\mu[f] \ge t\bigr) \le \exp\!\left(-\frac{2 (1 - \sqrt{\alpha \alpha^*})^2\,t^2}{\sum_{i \in \Lambda} \delta_i(f)^2}\right).
$$

## Depends on

- [Chazottes–Collet–Külske–Redig Gaussian concentration inequality](chazottes-collet-kulske-redig-gaussian-concentration.md)
- [Conditional distribution given the outside of a region](../../random-fields/gibbs-conditional-distributions/gibbs-conditional.md)
- [Dobrushin interdependence matrix and contraction constant](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/dobrushin-interdependence-matrix.md)

## Proof depends on

- [Chazottes–Collet–Külske–Redig Gaussian concentration inequality](chazottes-collet-kulske-redig-gaussian-concentration.md)
- [Conditional distribution given the outside of a region](../../random-fields/gibbs-conditional-distributions/gibbs-conditional.md)
- [Dobrushin interdependence matrix and contraction constant](../../../StatisticalMechanics/ensembles-and-thermodynamic-limit/dobrushin-and-pirogov-sinai/dobrushin-interdependence-matrix.md)

## Sources

- C. Külske, *Concentration inequalities for functions of Gibbs fields with application to diffraction and random Gibbs measures*, Comm. Math. Phys. 239 (2003), 29–51, Theorem 1, [Springer](https://doi.org/10.1007/s00220-003-0841-5).
- J.-R. Chazottes, P. Collet, C. Külske, and F. Redig, *Concentration inequalities for random fields via coupling*, Probab. Theory Relat. Fields 137(1–2) (2007), 201–225, Section 4, [Springer](https://doi.org/10.1007/s00440-006-0026-1).
- H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011), Chapter 8, [De Gruyter](https://doi.org/10.1515/9783110250329).
