# Replica-symmetric free-entropy formula for high-dimensional generalized linear models

Consider the generalized linear model with $m_n/n\to\alpha>0$, written as

$$
Y_\mu=\varphi\!\left(\frac1{\sqrt n}[\Phi X^*]_\mu,A_\mu\right)+\sqrt\Delta\,Z_\mu.
$$

Assume that: (1) $P_0$ has finite third moment and at least two support points; (2) for some $\gamma>0$, the $(2+\gamma)$ moments of $\varphi(n^{-1/2}[\Phi X^*]_1,A_1)$ are bounded uniformly in $n$; (3) the independent design entries have mean $0$, variance $1$, and uniformly bounded third moments; (4) for $P_A$-almost every $a$, the map $x\mapsto\varphi(x,a)$ is continuous almost everywhere; and (5) either $\Delta>0$, or $\Delta=0$ and $\varphi$ takes values in $\mathbb N$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 1).** The normalized expected log-partition function has the limit

$$
\lim_{n\to\infty}f_n
=\sup_{q\in[0,\rho]}\inf_{r\ge0}f_{\mathrm{RS}}(q,r;\rho)
=\sup_{(q,r)\in\Gamma}f_{\mathrm{RS}}(q,r;\rho).
$$

If $P_{\mathrm{out}}$ is informative—some $P_{\mathrm{out}}(y\mid\cdot)$ is not almost everywhere constant—then the two extrema are attained by the same pairs $(q,r)$.

## Depends on

- [Replica-symmetric potential and state-evolution fixed points of a generalized linear model](generalized-linear-model-replica-symmetric-potential.md)

## Proof depends on

- [Fundamental adaptive-interpolation sum rule for generalized linear models](generalized-linear-model-adaptive-interpolation-sum-rule.md): the scalar-channel identity under the strong interpolation hypotheses
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Bayes-optimal overlap identities

## Expansion

Complete the GLM-specific proof DAG by separating: (1) the free-entropy derivative and its overlap remainder (SI Proposition 3); (2) regularity of the two-dimensional adaptive flow and the matching lower and upper bounds (SI Propositions 6–8), whose upper-bound argument is not the rank-one Barbier–Macris argument; (3) relaxation from bounded priors, smooth bounded output functions and Gaussian designs to the theorem's hypotheses by prior truncation, output approximation, Lindeberg universality and the discrete zero-noise limit (SI Appendix C).

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 1 and Methods and Proofs, “Main Theorems” and “Sketch of Proof by the Adaptive Interpolation Method”; SI Appendix §2.1, Theorem 1, §4 and Appendix C, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
