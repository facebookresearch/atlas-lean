# Bayes-optimal free energy and MMSE of high-dimensional generalized linear models

For high-dimensional generalized linear models $Y_\mu \sim P_{\mathrm{out}}(\cdot \mid \Phi_\mu^\top X^* / \sqrt{N})$ with i.i.d. Gaussian design ($M / N \to \alpha$), two-layer adaptive interpolation proves the exact replica-symmetric mutual information and Bayes-optimal MMSE.

Let $N, M \ge 1$ grow proportionally with $M / N \to \alpha \in (0, \infty)$. Let $X^* = (X_1^*, \dots, X_N^*)$ have i.i.d. coordinates from a bounded-support (or sub-Gaussian) prior $P_X$ with second moment $\rho := \mathbb{E}[(X_1^*)^2] > 0$, let $\Phi \in \mathbb{R}^{M \times N}$ have i.i.d. $\mathcal{N}(0, 1)$ entries independent of $X^*$, and let the $M$ observations $Y = (Y_1, \dots, Y_M)$ be generated conditionally independently through a stochastic output channel $P_{\mathrm{out}}$:

$$
Y_\mu \;\sim\; P_{\mathrm{out}}\!\left(\cdot \;\Big|\; \frac{1}{\sqrt{N}} \sum_{i = 1}^{N} \Phi_{\mu i}\, X_i^*\right), \qquad \mu = 1, \dots, M
$$

(encompassing noisy linear regression, logistic/probit binary classification, $1$-bit compressed sensing, and phase retrieval $Y_\mu = |\Phi_\mu^\top X^* / \sqrt{N}| + \sigma Z_\mu$, under the regularity assumptions of Barbier–Krzakala–Macris–Miolane–Zdeborová (2019)).

For $(q, r) \in [0, \rho] \times [0, \infty)$, let $\psi_{P_X}(r) := \mathbb{E}\log \int \exp(r x X_0 + \sqrt{r} x Z - \frac{1}{2} r x^2)\, dP_X(x)$ be the scalar Gaussian-channel free entropy, and let

$$
\Psi_{P_{\mathrm{out}}}(q; \rho) := \mathbb{E}_{V, W, \widetilde{Y}}\biggl[\log \int P_{\mathrm{out}}\bigl(\widetilde{Y} \mid \sqrt{q}\, V + \sqrt{\rho - q}\, u\bigr)\, \frac{e^{-u^2/2}}{\sqrt{2\pi}}\, du\biggr]
$$

where $V, W \stackrel{\text{i.i.d.}}{\sim} \mathcal{N}(0, 1)$ and $\widetilde{Y} \sim P_{\mathrm{out}}(\cdot \mid \sqrt{q}\, V + \sqrt{\rho - q}\, W)$. Define the *GLM replica-symmetric potential*

$$
f_{\mathrm{RS}}(q, r; \alpha) := \psi_{P_X}(r) + \alpha\, \Psi_{P_{\mathrm{out}}}(q; \rho) - \frac{r q}{2}.
$$

**Theorem (Barbier–Krzakala–Macris–Miolane–Zdeborová, 2019, Theorem 1 and Corollary 1).** Under the regularity hypotheses of the source:

1. (Exact limiting free entropy and mutual information.) The quenched free entropy $f_N := N^{-1} \mathbb{E}\log Z_N(Y, \Phi)$ converges as $N \to \infty$ with $M / N \to \alpha$ to the exact two-variable extremum

$$
\lim_{N \to \infty} f_N = \sup_{q \in [0, \rho]} \inf_{r \ge 0}\, f_{\mathrm{RS}}(q, r; \alpha),
$$

with limiting mutual information $\lim_{N \to \infty} N^{-1} I(X^*; Y \mid \Phi) = \alpha \mathbb{E}[\log P_{\mathrm{out}}(Y_1 \mid \sqrt{\rho} V)] - \sup_{q \in [0, \rho]} \inf_{r \ge 0} f_{\mathrm{RS}}(q, r; \alpha)$.

2. (Exact asymptotic Bayes-optimal generalization and estimation error.) At every $\alpha > 0$ where the supremum over $q \in [0, \rho]$ is attained at a unique maximizer $q_*(\alpha)$, the Bayes-optimal matrix/vector MMSE satisfies

$$
\lim_{N \to \infty} \frac{1}{N^2}\, \mathbb{E}\Bigl[\bigl\|X^* (X^*)^\top - \mathbb{E}\bigl[X^* (X^*)^\top \mid Y, \Phi\bigr]\bigr\|_F^2\Bigr] = \rho^2 - q_*(\alpha)^2
$$

(and for non-sign-symmetric $P_{\mathrm{out}}$ or priors with nonzero mean, the vector MMSE converges to $\rho - q_*(\alpha)$).

## Depends on

- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Nishimori identity on the GLM posterior
- [Barbier–Macris adaptive interpolation scheme](barbier-macris-adaptive-interpolation-scheme.md): Barbier–Macris adaptive interpolation framework
- [Replica-symmetric mutual-information limit for rank-one matrix estimation](rank-one-matrix-estimation-mutual-information-limit.md): one-layer rank-one matrix estimation prototype of the replica-symmetric limit

## Proof depends on

- [Barbier–Macris adaptive interpolation scheme](barbier-macris-adaptive-interpolation-scheme.md): two-parameter coupled adaptive interpolation $(R_\varepsilon(t), Q_\varepsilon(t))$ decoupling both $X^*$ and the linear projections $\Phi X^* / \sqrt{N}$
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): overlap concentration under side-channel perturbation
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): extracting asymptotic MMSE from the derivative of the limiting free entropy

## Expansion

Break into: (1) construction of the coupled two-parameter adaptive interpolating GLM coupling the pre-activation $S_{t, \mu} = \sqrt{1 - t}(\Phi_\mu^\top X^* / \sqrt{N}) + \sqrt{q_\varepsilon(t)} V_\mu + \sqrt{\rho - q_\varepsilon(t)} W_\mu$ with a scalar side channel of SNR $R_\varepsilon(t)$; (2) Gaussian integration by parts and Nishimori identity yielding the exact bilinear remainder $\frac{1}{2}\mathbb{E}\langle (Q_N - q_\varepsilon'(t))(r_\varepsilon'(t) - \widetilde{Q}_N)\rangle$; (3) proving overlap concentration for both $Q_N$ and the dual overlap $\widetilde{Q}_N$ via $\varepsilon$-perturbation and Franz–Leone / concentration estimates; (4) establishing the matching upper and lower bounds $\sup_q \inf_r f_{\mathrm{RS}}(q, r; \alpha)$ via a two-dimensional adaptive ODE.

## Sources

- J. Barbier, F. Krzakala, N. Macris, L. Miolane, and L. Zdeborová, "Optimal errors and phase transitions in high-dimensional generalized linear models", *Proceedings of the National Academy of Sciences* 116 (2019), 5451–5460, Theorem 1 and Corollary 1, [doi:10.1073/pnas.1802705116](https://doi.org/10.1073/pnas.1802705116).
