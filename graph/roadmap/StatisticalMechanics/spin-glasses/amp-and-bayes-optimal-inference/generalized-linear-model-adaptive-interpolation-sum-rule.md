# Fundamental adaptive-interpolation sum rule for generalized linear models

Use the regular coupled generalized-linear-model interpolation with $s_n=\frac12n^{-1/16}$ and $B_n=[s_n,2s_n]^2$. Let $Q_n$ and $\langle\cdot\rangle_{n,t,\varepsilon}$ be its signal–replica overlap and Gibbs expectation. Suppose the paths satisfy

$$
q_\varepsilon(t)=\mathbb E\langle Q_n\rangle_{n,t,\varepsilon}
\qquad (t\in[0,1],\ \varepsilon\in B_n).
$$

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, SI Proposition 5).** If $m_n/n\to\alpha$, then

$$
\begin{aligned}
f_n={}&\frac1{s_n^2}\int_{B_n}\Bigg[
\psi_{P_0}\!\left(\int_0^1r_\varepsilon(t)\,dt\right)
+\alpha\Psi_{P_{\mathrm{out}}}\!\left(\int_0^1q_\varepsilon(t)\,dt;\rho\right)\\
&\hspace{52mm}-\frac12\int_0^1q_\varepsilon(t)r_\varepsilon(t)\,dt
\Bigg]d\varepsilon+o_n(1),
\end{aligned}
$$

where $o_n(1)\to0$ uniformly over the admissible interpolation paths.

## Depends on

- [Replica-symmetric potential and state-evolution fixed points of a generalized linear model](generalized-linear-model-replica-symmetric-potential.md)
- [Regular coupled adaptive interpolation for generalized linear models](generalized-linear-model-regular-adaptive-interpolation.md)

## Proof depends on

- [Coupled adaptive-interpolation endpoints for generalized linear models](generalized-linear-model-adaptive-interpolation-endpoints.md): the original and scalar-channel endpoint values
- [Overlap concentration along generalized-linear-model adaptive interpolation](generalized-linear-model-overlap-concentration.md): the adaptive condition removes the integrated overlap remainder
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Gaussian integration by parts is closed in terms of signal–replica overlaps

## Expansion

- Prove that for every $\varepsilon\in B_n$ and $t\in(0,1)$,
  $\frac{d}{dt}f_{n,\varepsilon}(t)=-\frac12\mathbb E\big\langle\big(\frac1n\sum_{\mu=1}^m u'_{Y_{t,\mu}}(S_{t,\mu})\,u'_{Y_{t,\mu}}(s_{t,\mu})-r_\varepsilon(t)\big)\big(Q_n-q_\varepsilon(t)\big)\big\rangle_{n,t,\varepsilon}+\frac{r_\varepsilon(t)}2\big(q_\varepsilon(t)-\rho\big)+o_n(1)$,
  where $u_y(x)=\ln P_{\mathrm{out}}(y\mid x)$, $S_{t,\mu}$ and $s_{t,\mu}$ are the interpolated inputs of the $\mu$th output for the planted signal and for a posterior sample, and $o_n(1)\to0$ uniformly in $t$, $\varepsilon$ and the interpolation functions (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 3 and Appendix A.5).
- Prove that for all sufficiently large $n$ along any sequence $m_n/n\to\alpha$, $\mathbb E\big\langle\big(\frac1n\sum_{\mu=1}^m u'_{Y_{t,\mu}}(S_{t,\mu})\,u'_{Y_{t,\mu}}(s_{t,\mu})-r_\varepsilon(t)\big)^2\big\rangle_{n,t,\varepsilon}$ is bounded by a constant depending only on $\varphi$ and $\alpha$, uniformly in $t$ and $\varepsilon$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Appendix A.6).

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Methods equation (19) and SI Appendix §4.3, Proposition 5 and equation (88), [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
