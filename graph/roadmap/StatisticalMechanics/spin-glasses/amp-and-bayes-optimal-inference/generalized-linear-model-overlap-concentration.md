# Overlap concentration along generalized-linear-model adaptive interpolation

Use the coupled generalized-linear-model interpolation with regular paths $(q_\varepsilon,r_\varepsilon)$, take $s_n=\frac12n^{-1/16}$ and $B_n=[s_n,2s_n]^2$, and assume the bounded-prior, smooth-bounded-output and i.i.d.-Gaussian-design hypotheses of that interpolation. Let

$$
Q_n:=\frac1n\sum_{i=1}^nX_i^*x_i
$$

be the signal–replica overlap under the interpolating posterior, whose Gibbs expectation is denoted by $\langle\cdot\rangle_{n,t,\varepsilon}$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, SI Proposition 4).** There is a constant $C=C(\varphi,S,\alpha)$ such that

$$
\frac1{s_n^2}\int_{B_n}d\varepsilon\int_0^1dt\,
\mathbb E\left\langle
\left(Q_n-\mathbb E\langle Q_n\rangle_{n,t,\varepsilon}\right)^2
\right\rangle_{n,t,\varepsilon}
\le \frac{C}{n^{1/8}}.
$$

In particular, after averaging over the vanishing two-dimensional perturbation, the overlap concentrates around its quenched Gibbs mean uniformly along the interpolation in integrated mean square.

## Depends on

- [Coupled adaptive-interpolation endpoints for generalized linear models](generalized-linear-model-adaptive-interpolation-endpoints.md)
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md)

## Proof depends on

- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): signal–replica moments are replaced by replica–replica moments
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): quenched free-entropy concentration under the Gaussian perturbations

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §4.3, Proposition 4 and equation (106), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
