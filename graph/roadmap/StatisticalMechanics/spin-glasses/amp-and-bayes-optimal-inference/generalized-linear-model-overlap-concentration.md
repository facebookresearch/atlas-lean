# Overlap concentration along generalized-linear-model adaptive interpolation

Use the regular coupled generalized-linear-model interpolation, take $s_n=\frac12n^{-1/16}$ and $B_n=[s_n,2s_n]^2$, and let $Q_n$ be its signal–replica overlap.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, SI Proposition 4).** There is a constant $C=C(\varphi,S,\alpha)$ such that

$$
\frac1{s_n^2}\int_{B_n}d\varepsilon\int_0^1dt\,
\mathbb E\left\langle
\left(Q_n-\mathbb E\langle Q_n\rangle_{n,t,\varepsilon}\right)^2
\right\rangle_{n,t,\varepsilon}
\le \frac{C}{n^{1/8}}.
$$

Thus the overlap concentrates around its quenched Gibbs mean in mean square after averaging over both the vanishing two-dimensional perturbation and interpolation time.

## Depends on

- [Regular coupled adaptive interpolation for generalized linear models](generalized-linear-model-regular-adaptive-interpolation.md)

## Proof depends on

- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): signal–replica moments are replaced by replica–replica moments
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): one input to quenched free-entropy concentration

## Expansion

Separate the two fluctuation estimates used in the source: (1) the thermal-fluctuation bound from concavity of the perturbed free entropy and the Nishimori identity (SI Lemma 29); (2) the quenched-fluctuation bound (SI Lemma 30), using the generalized-linear-model free-entropy concentration theorem (SI Theorem 6), with Efron–Stein/product-variable and Gaussian concentration inputs.

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §4.3, Proposition 4 and equation (106), and Appendix E.2, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
