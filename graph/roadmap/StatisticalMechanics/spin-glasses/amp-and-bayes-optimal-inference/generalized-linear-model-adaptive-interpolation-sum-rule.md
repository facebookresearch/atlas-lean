# Fundamental adaptive-interpolation sum rule for generalized linear models

Use the coupled generalized-linear-model interpolation under its bounded-prior, smooth-bounded-output and i.i.d.-Gaussian-design hypotheses. Let the paths $(q_\varepsilon,r_\varepsilon)$ be regular and suppose that they satisfy the adaptive condition

$$
q_\varepsilon(t)=\mathbb E\langle Q_n\rangle_{n,t,\varepsilon}
\qquad (t\in[0,1],\ \varepsilon\in B_n).
$$

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, SI Proposition 5).** If $m/n\to\alpha$, then

$$
\begin{aligned}
f_n={}&\frac1{s_n^2}\int_{B_n}\Bigg[
\psi_{P_0}\!\left(\int_0^1r_\varepsilon(t)\,dt\right)
+\alpha\Psi_{P_{\mathrm{out}}}\!\left(\int_0^1q_\varepsilon(t)\,dt;\rho\right)\\
&\hspace{52mm}-\frac12\int_0^1q_\varepsilon(t)r_\varepsilon(t)\,dt
\Bigg]d\varepsilon+o_n(1),
\end{aligned}
$$

where $o_n(1)\to0$ uniformly over the admissible interpolation paths. The identity expresses the original free entropy as the perturbation average of the two scalar free entropies and the bilinear correction appearing in the replica-symmetric potential.

## Depends on

- [Replica-symmetric potential of a high-dimensional generalized linear model](generalized-linear-model-replica-symmetric-potential.md)
- [Coupled adaptive-interpolation endpoints for generalized linear models](generalized-linear-model-adaptive-interpolation-endpoints.md)

## Proof depends on

- [Overlap concentration along generalized-linear-model adaptive interpolation](generalized-linear-model-overlap-concentration.md): the adaptive condition replaces the overlap by its concentrated mean and removes the integrated remainder
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Gaussian integration by parts is closed in terms of signal–replica overlaps

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Methods equation (19) and SI Appendix §4.3, Proposition 5 and equation (107), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
