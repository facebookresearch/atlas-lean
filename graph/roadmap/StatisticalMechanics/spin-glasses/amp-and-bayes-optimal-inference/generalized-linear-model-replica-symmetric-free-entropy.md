# Replica-symmetric free-entropy formula for high-dimensional generalized linear models

Consider the generalized linear model with measurement rate $m/n\to\alpha>0$, written in random-function form as

$$
Y_\mu=\varphi\!\left(\frac1{\sqrt n}[\Phi X^*]_\mu,A_\mu\right)+\sqrt\Delta\,Z_\mu,
$$

where $(A_\mu)$ and $(Z_\mu)$ are i.i.d., independent of $(X^*,\Phi)$, with $Z_\mu\sim\mathcal N(0,1)$. Suppose:

1. the prior $P_0$ has finite third moment and at least two points in its support;
2. for some $\gamma>0$, the $(2+\gamma)$ moments of the outputs $\varphi(n^{-1/2}[\Phi X^*]_1,A_1)$ are bounded uniformly in $n$;
3. the independent design entries have mean $0$, variance $1$, and uniformly bounded third moments;
4. for $P_A$-almost every $a$, the map $x\mapsto\varphi(x,a)$ is continuous almost everywhere; and
5. either the added Gaussian-noise variance satisfies $\Delta>0$, or $\Delta=0$ and $\varphi$ takes values in $\mathbb N$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 1).** The normalized expected log-partition function has the limit

$$
\lim_{n\to\infty}f_n
=\sup_{q\in[0,\rho]}\inf_{r\ge0}f_{\mathrm{RS}}(q,r;\rho)
=\sup_{(q,r)\in\Gamma}f_{\mathrm{RS}}(q,r;\rho).
$$

If $P_{\mathrm{out}}$ is informative—some $P_{\mathrm{out}}(y\mid\cdot)$ is not almost everywhere constant—then the two extrema are attained by the same pairs $(q,r)$.

## Depends on

- [Replica-symmetric potential of a high-dimensional generalized linear model](generalized-linear-model-replica-symmetric-potential.md)

## Proof depends on

- [Fundamental adaptive-interpolation sum rule for generalized linear models](generalized-linear-model-adaptive-interpolation-sum-rule.md): exact scalar-channel representation along adaptive paths
- [Overlap concentration along generalized-linear-model adaptive interpolation](generalized-linear-model-overlap-concentration.md): vanishing perturbation-averaged overlap fluctuations
- [Barbier–Macris adaptive interpolation scheme](barbier-macris-adaptive-interpolation-scheme.md): adaptive ODEs for the matching lower and upper bounds
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Bayes-optimal overlap identities used throughout the interpolation

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 1 and Methods §4.2; SI Appendix §2.1, Theorem 1, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
