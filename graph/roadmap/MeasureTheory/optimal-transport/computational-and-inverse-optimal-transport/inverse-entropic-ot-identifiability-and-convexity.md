# Identifiability up to marginal shifts and convexity of entropic inverse optimal transport

For a strictly positive discrete coupling $\hat{\pi} \in U(a, b)$ and fixed $\varepsilon > 0$, the ground cost matrix $C$ generating $\pi_\varepsilon(C) = \hat{\pi}$ is uniquely identified up to row and column shifts $C_{ij} \mapsto C_{ij} + \alpha_i + \beta_j$, and the IOT negative log-likelihood is convex in linear cost parameters.

**Theorem (Galichon–Salanié, 2022; Stuart–Wolfram, 2020; Dupuy–Galichon–Sun, 2019).** Let $n, m \ge 1$, let $a \in \mathbb{R}_{>0}^n$ and $b \in \mathbb{R}_{>0}^m$ satisfy $\sum_i a_i = \sum_j b_j = 1$, fix $\varepsilon > 0$, and let $\hat{\pi} \in U(a, b)$ be a discrete coupling with strictly positive entries ($\hat{\pi}_{ij} > 0$ for all $i, j$).

1. **Exact identifiability up to marginal gauge:** A cost matrix $C \in \mathbb{R}^{n \times m}$ satisfies $\pi_\varepsilon(C) = \hat{\pi}$ if and only if there exist vectors $\alpha \in \mathbb{R}^n$ and $\beta \in \mathbb{R}^m$ such that

$$
C_{ij} = -\varepsilon \log \hat{\pi}_{ij} + \alpha_i + \beta_j \qquad \text{for all } 1 \le i \le n,\ 1 \le j \le m.
$$

In particular, imposing the normalization $C_{i, m} = 0$ ($1 \le i \le n$) and $C_{n, j} = 0$ ($1 \le j \le m$) identifies $C$ uniquely via the log cross-ratios $C_{ij} = -\varepsilon \log \frac{\hat{\pi}_{ij} \hat{\pi}_{nm}}{\hat{\pi}_{im} \hat{\pi}_{nj}}$.
2. **Convexity of linear parametric IOT:** For any linear cost parameterization $C(\theta) = \sum_{\ell=1}^p \theta_\ell \Phi^{(\ell)}$ ($\theta \in \mathbb{R}^p$, $\Phi^{(\ell)} \in \mathbb{R}^{n \times m}$), the loss function

$$
L(\theta) := D\bigl(\hat{\pi} \,\|\, \pi_\varepsilon(C(\theta))\bigr)
$$

is smooth and convex on $\mathbb{R}^p$, with gradient $\frac{\partial L}{\partial \theta_\ell}(\theta) = \varepsilon^{-1} \bigl\langle \hat{\pi} - \pi_\varepsilon(C(\theta)),\, \Phi^{(\ell)} \bigr\rangle$.

**Proof.** By the Gibbs-kernel characterization, $\pi_\varepsilon(C)_{ij} = a_i b_j \exp((f_i + g_j - C_{ij})/\varepsilon)$, so $\pi_\varepsilon(C) = \hat{\pi}$ holds iff $C_{ij} = -\varepsilon \log \hat{\pi}_{ij} + (f_i + \varepsilon \log a_i) + (g_j + \varepsilon \log b_j)$, giving (1). For (2), substituting $\pi_\varepsilon(C)$ into $D(\hat{\pi} \,\|\, \pi_\varepsilon(C))$ and applying strong duality for entropic OT gives

$$
\varepsilon\, D\bigl(\hat{\pi} \,\|\, \pi_\varepsilon(C)\bigr) = \langle C, \hat{\pi} \rangle + \varepsilon D(\hat{\pi} \,\|\, a \otimes b) - \mathrm{OT}_\varepsilon(a, b; C).
$$

Because $C \mapsto \mathrm{OT}_\varepsilon(a, b; C) = \min_{P \in U(a, b)} (\langle C, P \rangle + \varepsilon D(P \,\|\, a \otimes b))$ is the infimum of affine functions of $C$, it is concave in $C$ with gradient $\nabla_C \mathrm{OT}_\varepsilon(a, b; C) = \pi_\varepsilon(C)$ by Danskin's theorem. Hence $C \mapsto D(\hat{\pi} \,\|\, \pi_\varepsilon(C))$ is convex in $C$, and composing with the linear map $\theta \mapsto C(\theta)$ yields convexity and the stated gradient.

## Depends on

- [Static inverse optimal transport problem for ground-cost recovery](inverse-optimal-transport-cost-recovery.md)
- [Strong duality and Schrödinger system for entropic optimal transport](entropic-ot-dual-and-schrodinger-system.md)

## Proof depends on

- [Static inverse optimal transport problem for ground-cost recovery](inverse-optimal-transport-cost-recovery.md)
- [Strong duality and Schrödinger system for entropic optimal transport](entropic-ot-dual-and-schrodinger-system.md)

## Sources

- A. Galichon and B. Salanié, [*Cupid's invisible hand: social surplus and identification in matching models*](https://doi.org/10.1093/restud/rdab090), Rev. Econ. Stud. 89(5) (2022), 2600–2629: Section 3.
- A. M. Stuart and M.-T. Wolfram, [*Inverse optimal transport*](https://doi.org/10.1137/19M1261122), SIAM J. Appl. Math. 80(1) (2020), 599–619: Sections 2 and 3 (entropic inverse OT formulation).
- A. Dupuy, A. Galichon, and Y. Sun, [*Estimating matching affinity matrices under low-rank constraints*](https://doi.org/10.1093/imaiai/iaz015), Inf. Inference 8(4) (2019), 677–689: Section 3.1, Proposition 1.
