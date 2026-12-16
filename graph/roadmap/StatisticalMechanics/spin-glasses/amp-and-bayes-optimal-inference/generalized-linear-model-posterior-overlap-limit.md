# Posterior-overlap limit for high-dimensional generalized linear models

Assume the hypotheses of the replica-symmetric free-entropy theorem, suppose that $P_{\mathrm{out}}$ is informative, assume that $P_0$ has moments of every order, and let $\alpha\in D^*$ with unique optimizing overlap $q^*(\alpha)$.

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 2).** If $x$ is an independent sample from the posterior $P(\,\cdot\mid Y,\Phi)$, then

$$
\left|\frac1n\sum_{i=1}^n x_iX_i^*\right|
\xrightarrow[n\to\infty]{\ \mathrm{prob.}\ }q^*(\alpha).
$$

The absolute value accounts for output channels that leave the global sign of the planted signal unidentifiable.

Write $Q_n=\frac1n\sum_{i=1}^n x_iX_i^*$ for the signed normalized inner product. The theorem concerns $|Q_n|$; the covariance in the expansion below keeps the sign of $Q_n$.

## Depends on

- [Uniqueness of the generalized-linear-model overlap optimizer except at countably many rates](generalized-linear-model-overlap-optimizer-uniqueness.md)

## Proof depends on

- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): side-channel differentiation gives the upper overlap bound
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): posterior replicas have the same overlap moments as the planted signal
- [Portmanteau: upper bound on closed sets](../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-upper-bound-on-closed-sets.md): a limit in law of $(|Q_n|)$ stays below $q^*(\alpha)$

## Expansion

- Prove that $\mathbb P\big(|Q_n|\ge q^*(\alpha)+\epsilon\big)\to0$ for every $\alpha\in D^*$ and $\epsilon>0$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 9).
- Prove that for $\lambda\ge0$, an integer $p\ge1$ and the extra observation $Y'=\sqrt{\lambda/n^{2p-1}}\,(X^*)^{\otimes2p}+Z'$, where $Z'$ has iid $N(0,1)$ entries independent of the signal, design, data and posterior draw, $\frac1nI(X^*;Y,Y'\mid\Phi)\to\inf_{q\in[0,\rho]}\sup_{r\ge0}\big\{I_{P_0}(r+2p\lambda q^{2p-1})+\alpha I_{P_{\mathrm{out}}}(q)-\frac r2(\rho-q)+\frac{2p-1}2\lambda q^{2p}-\rho p\lambda q^{2p-1}+\frac\lambda2\rho^{2p}\big\}$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 10).
- Prove that every subsequence of $(Q_n)$ has a further subsequence converging in law to some $Q$ (used without proof in Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI §5.3.2).
- Prove that every such limit satisfies $|Q|\le q^*(\alpha)$ almost surely (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Lemma 13).
- Assume the design rows are iid. Let $\Phi_{\mathrm{new}}$ be an independent copy of a design row, independent of the signal, design, data and posterior draw. Given its planted projection $n^{-1/2}X^*\cdot\Phi_{\mathrm{new}}$, draw $Y_{\mathrm{new}}$ independently through $P_{\mathrm{out}}$. Write $\nu$ for the output reference measure (counting measure in the discrete case). Prove that if $Q_n\to Q$ in law, then $\big(n^{-1/2}x\cdot\Phi_{\mathrm{new}},n^{-1/2}X^*\cdot\Phi_{\mathrm{new}}\big)$ converges in law to $(Z_1,Z_2)$, centered Gaussian given $Q$ with variances $\rho$ and covariance $Q$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Lemma 14).
- Prove that for continuous bounded $f$, $\mathcal E_{f,n}(\alpha)=\mathrm{MMSE}(f(Y_{\mathrm{new}})\mid\Phi_{\mathrm{new}},Y,\Phi)$ converges along that subsequence to $\frac12\mathbb E[h_f(Z_1,Z_2)]$, where $h_f(a,b)=\iint(f(y_1)-f(y_2))^2P_{\mathrm{out}}(y_1\mid a)P_{\mathrm{out}}(y_2\mid b)\,\nu(dy_1)\,\nu(dy_2)$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 11).
- Prove that $\mathcal E_{f,n}(\alpha)\to\mathcal E_f(q^*(\alpha))$ for every $\alpha\in D^*$ and every [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f$ with $\mathbb E|f(Y_1)|^{2+\gamma}$ bounded in $n$ for some $\gamma>0$, where $\mathcal E_f(q)$ is the minimum mean-square error of $f$ of the second scalar channel's output given $V$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Theorem 4).
- For real measurable $f$ square-integrable under the scalar output law, prove that $H_f(q)=\frac12\mathbb E\,h_f(G^{(q)})$, with $G^{(q)}$ centered Gaussian with variances $\rho$ and covariance $q$, satisfies $H_f(q)\ge H_f(|q|)$ on $[-\rho,\rho]$ (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Lemma 15).
- For real measurable $f$ square-integrable under the scalar output law, prove that $\mathcal E_f$ is strictly decreasing on $[0,\rho]$ when $x\mapsto\int f(y)P_{\mathrm{out}}(y\mid x)\,\nu(dy)$ is not [almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) constant (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 23).
- Prove that an informative channel admits a continuous bounded $f$ for which $x\mapsto\int f(y)P_{\mathrm{out}}(y\mid x)\,\nu(dy)$ is not almost everywhere constant (Barbier, Krzakala, Macris, Miolane and Zdeborová, 2019, SI Proposition 24).

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 2; SI Appendix §2.2, Theorem 2, and §5.3, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
