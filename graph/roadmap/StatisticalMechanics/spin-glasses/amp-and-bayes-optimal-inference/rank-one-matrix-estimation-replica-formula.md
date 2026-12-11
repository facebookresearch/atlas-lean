# Replica-symmetric mutual information formula for rank-one matrix estimation

For rank-one symmetric spiked Wigner estimation $Y = \sqrt{\lambda / N}\, X^*(X^*)^\top + Z$ with unit-variance symmetric Gaussian noise $Z$ and i.i.d. prior $P_X$, the limiting mutual information equals $\inf_{q \ge 0} \{\frac{\lambda}{4}(\rho - q)^2 + I_{P_X}(\lambda q)\}$.

Let $P_X$ be a probability distribution on $\mathbb{R}$ with finite second moment $\rho := \mathbb{E}[X^2] > 0$ (and finite fourth moment, or bounded support lifted by truncation), let $X^* = (X_1^*, \dots, X_N^*)$ have i.i.d. coordinates drawn from $P_X$, and for $\lambda \ge 0$ observe the symmetric rank-one spiked Wigner matrix

$$
Y = \sqrt{\frac{\lambda}{N}}\, X^* (X^*)^\top + Z,
$$

where $Z$ is a symmetric Gaussian noise matrix independent of $X^*$ with independent entries $Z_{ij} \sim \mathcal{N}(0, 1)$ for $i < j$ and $Z_{ii} \sim \mathcal{N}(0, 2)$ (so $Z / \sqrt{N} \sim \mathrm{GOE}(N)$ with limiting semicircle support $[-2, 2]$).

For $\gamma \ge 0$, let $I_{P_X}(\gamma) := I(X; \sqrt{\gamma}\, X + \widetilde{Z})$ ($X \sim P_X$, $\widetilde{Z} \sim \mathcal{N}(0, 1)$ independent) denote the scalar Gaussian-channel mutual information, and define the *replica-symmetric potential*

$$
i_{\mathrm{RS}}(q; \lambda) := \frac{\lambda}{4}\, (\rho - q)^2 + I_{P_X}(\lambda q), \qquad q \in [0, \rho].
$$

**Theorem (Lelarge–Miolane, 2019, Theorem 1; Barbier–Macris, 2019, Theorem 1).**

1. (Exact limiting mutual information.) For every $\lambda \ge 0$,

$$
\lim_{N \to \infty} \frac{1}{N}\, I(X^*; Y) = \inf_{q \in [0, \rho]} i_{\mathrm{RS}}(q; \lambda)
= \inf_{q \in [0, \rho]} \biggl\{\frac{\lambda}{4}\, (\rho - q)^2 + I_{P_X}(\lambda q)\biggr\}.
$$

2. (Exact asymptotic Bayes-optimal matrix MMSE.) Let $D \subset (0, \infty)$ be the set (having full Lebesgue measure and countable complement) of values $\lambda > 0$ at which $\lambda \mapsto \inf_{q \in [0, \rho]} i_{\mathrm{RS}}(q; \lambda)$ is differentiable, equivalently where $q \mapsto i_{\mathrm{RS}}(q; \lambda)$ has a unique global minimizer $q_*(\lambda) \in [0, \rho]$. Then for every $\lambda \in D$,

$$
\lim_{N \to \infty} \frac{1}{N^2}\, \mathbb{E}\Bigl[\bigl\|X^* (X^*)^\top - \mathbb{E}\bigl[X^* (X^*)^\top \mid Y\bigr]\bigr\|_F^2\Bigr]
= \rho^2 - q_*(\lambda)^2,
$$

where $q_*(\lambda)$ solves the scalar self-consistency equation $q = \rho - \operatorname{MMSE}_{P_X}(\lambda q) = \mathbb{E}\bigl[\mathbb{E}[X \mid \sqrt{\lambda q}\, X + \widetilde{Z}]^2\bigr]$.

## Depends on

- [Spiked Wigner model and the BBP spectral phase transition](spiked-wigner-model-and-bbp-spectral-transition.md): spiked Wigner observation model (rescaled by $\sqrt{N}$ to unit noise variance)
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): Nishimori overlap identity
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): I-MMSE relation linking $\frac{d}{d\lambda} N^{-1} I(X^*; Y)$ to matrix MMSE
- [Barbier–Macris adaptive interpolation scheme](barbier-macris-adaptive-interpolation-scheme.md): Barbier–Macris adaptive interpolation path $R_\varepsilon(t)$ and remainder identity

## Proof depends on

- [Barbier–Macris adaptive interpolation scheme](barbier-macris-adaptive-interpolation-scheme.md): constant-path mutual-information upper bound and ODE-chosen adaptive-path matching lower bound
- [Nishimori identity for Bayes-optimal planted inference](nishimori-identity-for-bayesian-inference.md): overlap concentration around $\mathbb{E}[\langle Q_N \rangle]$ under $\varepsilon$-perturbation
- [Guo–Shamai–Verdú I-MMSE identity for Gaussian channels](i-mmse-relation-for-gaussian-channels.md): differentiating the limiting concave mutual-information curve via Griffiths' lemma to extract $\rho^2 - q_*(\lambda)^2$

## Expansion

Break into: (1) free-energy concentration of $N^{-1}\log Z_{N,\varepsilon}(t)$ around $f_{N,\varepsilon}(t)$ via Gaussian Lipschitz / Efron–Stein concentration; (2) Nishimori overlap concentration — proving that $\int_{s_N}^{2 s_N} \mathbb{E}[\langle (Q_N - \mathbb{E}\langle Q_N\rangle)^2\rangle_{t,\varepsilon}]\,d\varepsilon \to 0$ using convexity of $f_{N,\varepsilon}$ in $\varepsilon$; (3) adaptive ODE existence and flow-invertibility (Liouville Jacobian bound $\ge 1$) yielding both upper and lower bounds matching $\inf_q i_{\mathrm{RS}}(q;\lambda)$; (4) Griffiths' lemma for sequences of concave functions combined with matrix I-MMSE to obtain the MMSE limit.

## Sources

- J. Barbier and N. Macris, "The adaptive interpolation method: a simple scheme to prove replica formulas in Bayesian inference", *Probability Theory and Related Fields* 174 (2019), 1133–1185, Theorem 1 and Corollary 1, [doi:10.1007/s00440-018-0879-0](https://doi.org/10.1007/s00440-018-0879-0).
- M. Lelarge and L. Miolane, "Fundamental limits of symmetric low-rank matrix estimation", *Probability Theory and Related Fields* 173 (2019), 859–929, Theorems 1 and 2, [doi:10.1007/s00440-018-0845-x](https://doi.org/10.1007/s00440-018-0845-x).
