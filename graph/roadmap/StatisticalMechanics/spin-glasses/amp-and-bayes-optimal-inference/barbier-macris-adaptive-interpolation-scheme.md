# Barbier–Macris adaptive interpolation scheme

The Barbier–Macris adaptive interpolation method generalizes Guerra's linear interpolation by letting the decoupled scalar SNR path $R_\varepsilon(t)$ obey an overlap-driven ODE, yielding an exact free-entropy derivative identity with a quadratic overlap-variance remainder.

Consider the symmetric rank-one matrix estimation model $Y = \sqrt{\frac{\lambda}{N}}\, X^* (X^*)^\top + Z$ with unit-variance symmetric Gaussian noise ($Z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$, $Z_{ii} \sim \mathcal{N}(0, 2)$ independently, so $Z / \sqrt{N} \sim \mathrm{GOE}(N)$) and i.i.d. prior $X_i^* \stackrel{\text{i.i.d.}}{\sim} P_X$ of bounded support (or finite fourth moment) and second moment $\rho := \mathbb{E}[(X_1^*)^2] > 0$.

Fix a small perturbation parameter $\varepsilon \in [s_N, 2 s_N]$ (with $s_N \to 0$ slowly, e.g. $s_N = N^{-1/16}$) and a continuously differentiable nonnegative *interpolation function* $r_\varepsilon : [0, 1] \to [0, \rho]$ defining the integrated scalar-channel SNR trajectory

$$
R_\varepsilon(t) := \varepsilon + \lambda \int_{0}^{t} r_\varepsilon(s)\, ds, \qquad t \in [0, 1].
$$

For each interpolation time $t \in [0, 1]$, define the *interpolating observation channels*

$$
Y_t := \sqrt{\frac{(1 - t)\lambda}{N}}\, X^* (X^*)^\top + Z,
\qquad
\widetilde{Y}_t := \sqrt{R_\varepsilon(t)}\, X^* + \widetilde{Z},
$$

where $Z$ (symmetric unit-variance Gaussian) and $\widetilde{Z} \sim \mathcal{N}(0, I_N)$ are independent noise realizations, and define the *interpolating free entropy*

$$
f_{N, \varepsilon}(t) := \frac{1}{N}\, \mathbb{E}\log \int \exp\Bigl(-H_{N, t}(x; Y_t, \widetilde{Y}_t)\Bigr)\, dP_X^{\otimes N}(x),
$$

where $H_{N, t}(x; Y_t, \widetilde{Y}_t)$ is the negative log-likelihood (up to $x$-independent constants) of $(Y_t, \widetilde{Y}_t)$ given $x$.

**Lemma (Adaptive interpolation boundary and remainder identity; Barbier–Macris, 2019, §§2–3).**

1. (Boundary endpoints.) At $t = 0$, $f_{N, \varepsilon}(0) = f_N(\lambda) + O(\varepsilon)$ recovers the coupled rank-one matrix free entropy. At $t = 1$, the matrix channel vanishes and $f_{N, \varepsilon}(1) = \psi_{P_X}(R_\varepsilon(1))$ decouples completely into $N$ independent scalar Gaussian channels with free entropy $\psi_{P_X}(\gamma) := \mathbb{E}\log \int \exp(\gamma x X_0 + \sqrt{\gamma} x \widetilde{Z}_0 - \frac{1}{2}\gamma x^2)\, dP_X(x)$.

2. (Adaptive remainder identity.) Differentiating via Gaussian integration by parts and the Nishimori identity gives, for all $t \in (0, 1)$,

$$
\frac{d}{dt}\, f_{N, \varepsilon}(t) = \frac{\lambda}{4}\, r_\varepsilon(t)^2 - \frac{\lambda}{4}\, \mathbb{E}\Bigl[\bigl\langle \bigl(Q_N - r_\varepsilon(t)\bigr)^2 \bigr\rangle_{t, \varepsilon}\Bigr] + o_N(1),
$$

where $Q_N := \frac{1}{N} \langle x, X^*\rangle$ is the normalized signal–replica overlap. Consequently, choosing a constant path $r_\varepsilon(t) \equiv q$ gives $f_{N, \varepsilon}(1) - f_{N, \varepsilon}(0) \le \frac{\lambda}{4} q^2 + o_N(1)$, yielding the *free-entropy lower bound* $f_N(\lambda) \ge \psi_{P_X}(\lambda q) - \frac{\lambda}{4} q^2 + o_N(1)$ (equivalently the *mutual-information upper bound* $N^{-1} I(X^*; Y) \le \frac{\lambda}{4}(\rho - q)^2 + I_{P_X}(\lambda q) + o_N(1)$). Conversely, choosing $r_\varepsilon(t)$ adaptively to solve the Cauchy–Lipschitz ODE $r_\varepsilon(t) = \mathbb{E}[\langle Q_N \rangle_{t, \varepsilon}]$ makes the remainder equal to the overlap variance $\operatorname{Var}(Q_N)$, which vanishes upon $\varepsilon$-averaging by Nishimori overlap concentration, yielding the matching upper bound on $f_N(\lambda)$ (lower bound on mutual information).

## Depends on

- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Nishimori identity equating $\mathbb{E}\langle Q_N \rangle$ and $\mathbb{E}\langle Q_N^2 \rangle$ across signal and replica
- [Spiked Wigner model and the BBP spectral phase transition](spiked-wigner-model-and-bbp-spectral-transition.md): rank-one spiked Wigner observation channel (rescaled to unit noise variance)

## Proof depends on

- [Stein's lemma](../../../Probability/statistical-estimation/stein-s-lemma-and-james-stein-estimation/integrable-and-integral-sub-mul-gaussian.md): Gaussian integration by parts differentiating $f_{N,\varepsilon}(t)$ with respect to $t$
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Nishimori identity completing the square $-\frac{\lambda}{4}(Q_N - r_\varepsilon(t))^2 + \frac{\lambda}{4} r_\varepsilon(t)^2$

## Background

- [Guerra's replica-symmetry-breaking bound for the SK model at every system size](../sherrington-kirkpatrick-model/free-energy-le-parisi-functional.md): Guerra's non-adaptive linear interpolation scheme that adaptive interpolation generalizes

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, §§2–3, [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
