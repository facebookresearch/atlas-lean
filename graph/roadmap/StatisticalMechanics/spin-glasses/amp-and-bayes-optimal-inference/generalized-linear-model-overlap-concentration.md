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

- Define $L=\frac1n\sum_{i=1}^n\big(\frac{x_i^2}2-x_iX_i^*-\frac{x_iZ'_i}{2\sqrt{R_1}}\big)$, where $x$ is a posterior sample, $R_1=R_1(t,\varepsilon)$ is the signal-to-noise ratio of the side observations $Y'_{t,i}=\sqrt{R_1}X_i^*+Z'_i$, and $Z'_i$ is their Gaussian noise (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2018, arXiv:1708.03395v3, Appendix E.2, p. 95).
- Prove that $\mathbb E\langle(L-\mathbb E\langle L\rangle_{n,t,\varepsilon})^2\rangle_{n,t,\varepsilon}\ge\frac14\mathbb E\langle(Q_n-\mathbb E\langle Q_n\rangle_{n,t,\varepsilon})^2\rangle_{n,t,\varepsilon}$ (used without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2018, arXiv:1708.03395v3, Appendix E.2, (239)–(240), p. 95, citing Barbier and Macris, 2018, *The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference*, §6).
- Prove that $\int_{B_n}\mathbb E\langle(L-\langle L\rangle_{n,t,\varepsilon})^2\rangle_{n,t,\varepsilon}\,d\varepsilon\le\rho(1+\rho)/n$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2018, arXiv:1708.03395v3, Appendix E.2, Lemma 29 and its proof, pp. 96–97).
- Prove that under the strong hypotheses (H1)–(H3) of §4 (prior supported in $[-S,S]$; $\varphi$ bounded and $C^2$ in its first argument with bounded first and second derivatives; independent standard Gaussian design entries), the interpolating partition function satisfies $\mathrm{Var}\big(\frac1n\ln Z_{t,\varepsilon}\big)\le C(\varphi,S,\alpha)/n$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2018, arXiv:1708.03395v3, Appendix E.1, Theorem 6, p. 90, with (H1)–(H3) of §4, p. 44).
- Prove that $\int_{B_n}\mathbb E\big[(\langle L\rangle_{n,t,\varepsilon}-\mathbb E\langle L\rangle_{n,t,\varepsilon})^2\big]\,d\varepsilon\le C(\varphi,S,\alpha)/n^{1/4}$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2018, arXiv:1708.03395v3, Appendix E.2, Lemma 30 and its proof, pp. 96–99).

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, SI Appendix §4.3, Proposition 4 and equation (87), and Appendix E.2, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
- arXiv:1708.03395v3 (2018), read; published as Proc. Natl. Acad. Sci. USA 116 (2019), 5451–5460, with SI Appendix.
