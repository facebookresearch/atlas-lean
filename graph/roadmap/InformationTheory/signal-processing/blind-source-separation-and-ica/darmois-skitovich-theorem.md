# Darmois–Skitovich theorem

If two linear combinations of mutually independent real random variables are independent of each other, then every summand that appears with nonzero coefficients in both combinations must have a (possibly degenerate) Gaussian law.

**Theorem (Darmois 1953, Skitovich 1953).** Let $d \ge 2$ and let $S_1, \dots, S_d$ be mutually independent real-valued random variables on a probability space. Let $a_1, \dots, a_d, b_1, \dots, b_d \in \mathbb{R}$, and form the linear statistics

$$
L_1 = \sum_{j=1}^d a_j S_j, \qquad L_2 = \sum_{j=1}^d b_j S_j.
$$

If $L_1$ and $L_2$ are independent, then every $S_j$ for which $a_j b_j \ne 0$ has a Gaussian distribution (possibly degenerate, i.e. a point mass when its variance is zero). No moment assumption on $S_1, \dots, S_d$ is required.

## Depends on

None.

## Proof depends on

- [Characteristic function of a sum of independent random variables](../../../Probability/characteristic-functions/independence-and-characteristic-functions/characteristic-function-independent-sum.md)
- [Cramér's decomposition theorem](../../../Probability/characteristic-functions/cramer-decomposition-theorem/cramer-decomposition.md)

## Expansion

Break the classical characteristic-function proof into four sub-lemmas: (1) symmetrization $S_j' = S_j - \tilde{S}_j$ with an independent copy $\tilde{S}$ produces strictly positive characteristic functions $\phi_j(t) = |\varphi_j(t)|^2$ on a neighborhood $(-\delta, \delta)$ of zero satisfying the functional equation $\sum_{j=1}^d \psi_j(a_j u + b_j v) = \sum_{j=1}^d \psi_j(a_j u) + \sum_{j=1}^d \psi_j(b_j v)$ for $\psi_j = \log \phi_j$; (2) iterated finite-difference elimination across distinct ratios $b_j / a_j$ shows that each $\psi_j$ with $a_j b_j \ne 0$ is a polynomial on a neighborhood of zero; (3) Marcinkiewicz's theorem (or positive-definiteness of $\exp(P(t))$ via fourth differences) forces the polynomial degree to be at most $2$, so each symmetrized $S_j'$ is Gaussian; (4) Cramér's decomposition theorem lifts Gaussianity from $S_j - \tilde{S}_j$ back to $S_j$.

## Sources

- G. Darmois, "Analyse générale des liaisons stochastiques: Étude particulière de l'analyse factorielle linéaire", *Revue de l'Institut International de Statistique* 21(1/2) (1953), 2–8, [doi:10.2307/1401511](https://doi.org/10.2307/1401511).
- V. P. Skitovich, "On a property of the normal distribution", *Doklady Akademii Nauk SSSR* 89 (1953), 217–219.
- A. M. Kagan, Yu. V. Linnik and C. R. Rao, *Characterization Problems in Mathematical Statistics*, Wiley, 1973, Theorem 3.1.1.
- P. Comon, "Independent component analysis, A new concept?", *Signal Processing* 36(3) (1994), 287–314, Appendix A.7, Theorem 19, [doi:10.1016/0165-1684(94)90029-9](https://doi.org/10.1016/0165-1684(94)90029-9).
