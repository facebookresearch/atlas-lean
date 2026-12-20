# Capacity of the Gaussian MIMO channel by water-filling

This node covers the capacity of a fixed linear Gaussian vector channel. Let $H$ be a real $r \times t$ matrix, $R$ a positive-definite
$r \times r$ noise covariance and $P > 0$, and consider $Y = HX + Z$ with $Z \sim N(0, R)$ independent of $X$ and the power constraint
$\mathbb{E}\|X\|^2 \le P$. Then the supremum of the mutual information $I(X; Y)$ over input laws satisfying the constraint equals

$$C = \max_{K \succeq 0,\ \operatorname{tr}K \le P}\ \tfrac12\log\det\big(I + R^{-1}HKH^{\mathsf T}\big) = \sum_i \tfrac12\log^+(\mu\,\sigma_i),$$

where, for $H \ne 0$, $\sigma_i$ are the positive eigenvalues of $H^{\mathsf T}R^{-1}H$ and the water level $\mu > 0$ is the unique solution of
$\sum_i (\mu - 1/\sigma_i)^+ = P$; for $H = 0$ the output is independent of the input and $C = 0$. For $H \ne 0$ the supremum is attained by a centred Gaussian input whose covariance is diagonal in the eigenbasis of
$H^{\mathsf T}R^{-1}H$ with entries $(\mu - 1/\sigma_i)^+$.

## Depends on

- [Mutual information of a joint probability measure](../../entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Power Constraint](../../information-inequalities/gaussian-channels-and-kl-divergence/linear-gaussian-joint-law/power-constraint.md)
- [Channel matrix HᵀR⁻¹H](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/channel-gram.md)
- [Channel eigenvalues](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/channel-eigenvalues.md)
- [Orthogonal eigenbasis of the channel Gram matrix](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/input-basis.md)
- [Water-level sum](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/water-filling-certificate/water-level-sum.md)
- [Water-filling allocation](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/water-filling-certificate/water-filling.md)

## Proof depends on

- [Canonical joint law of `(X, H X + Z)`](../../information-inequalities/gaussian-channels-and-kl-divergence/linear-gaussian-joint-law/map-prod-eq-comp-prod-noise-kernel.md)
- [Measure Mutual Information linear Gaussian Channel le i Sup](log-determinant-converse-for-the-linear-gaussian/measure-mutual-information-linear-gaussi-2.md)
- [Determinant ratio of a Gaussian channel](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/det-ratio.md)
- [Log det ratio nonneg](log-determinant-mutual-information-of-a-gaussian/log-det-ratio-nonneg.md)
- [Mutual information of the Gaussian-input linear Gaussian channel](log-determinant-mutual-information-of-a-gaussian/measure-mutual-information-linear-gaussi.md)
- [Integral quadratic multivariate Gaussian](../../information-inequalities/gaussian-channels-and-kl-divergence/vector-gaussian-kl-divergence/integral-quadratic-multivariate-gaussian.md)
- [Diagonal reduction of the Gaussian channel determinant](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/gaussian-channel-diagonal-reduction.md)
- [Allocated powers are nonnegative](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/power-allocation-nonneg.md)
- [The channel eigenbasis is orthogonal](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/input-basis-orthogonal.md)
- [Orthogonal diagonalization of the channel Gram matrix](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/channel-gram-eq-spectral.md)
- [Determinant ratio for a covariance diagonal in the channel eigenbasis](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/det-ratio-eq-prod-of-orthogonal-diagonal.md)
- [A channel with zero gains has determinant ratio one](../../../LinearAlgebra/positive-definite-matrices/determinant-inequalities/diagonal-reduction-of-gaussian-channel-determina/det-ratio-eq-one-of-channel-eigenvalues.md)
- [Existence of the water level](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/water-filling-certificate/exists-water-level-sum-eq.md)
- [A water level with positive power is positive](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/water-filling-certificate/pos-of-water-level-sum-eq.md)
- [Total water-filling power](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/water-filling-certificate/sum-water-filling.md)
- [Water-filling is optimal](../../../Analysis/convex-analysis-and-variations/convex-programs-and-certificates/water-filling-certificate/is-max-on-water-filling.md)

## Expansion

- Prove that every Hermitian $n\times n$ matrix $A$ over $\mathbb R$ or $\mathbb C$ equals $UDU^*$ for a unitary matrix $U$, whose columns are an orthonormal eigenvector basis of $A$, and the real diagonal matrix $D$ of the corresponding eigenvalues (The mathlib Community, 2026, `Matrix.IsHermitian.spectral_theorem`).

The pages above give each step of the proof that these sources follow, in bits and with the gains $\sigma_i$ the eigenvalues of $H^{\mathsf T} R^{-1} H$ in the eigenbasis that the spectral theorem chooses: the converse for every input law under the power constraint, which with the nonnegativity of the determinant ratio's logarithm bounds $C$ by the supremum of $\tfrac12 \log_2 \big(\det(R + HKH^{\mathsf T}) / \det R\big)$; the mutual information and the second moment $\operatorname{tr} K$ of the input $\mathcal{N}(0, K)$, which attain each value of that supremum; the diagonal reduction, which bounds the determinant ratio of $K$ by $\prod_i (1 + \sigma_i p_i)$ for nonnegative powers $p_i$ with the trace of $K$; the equality of the determinant ratio and that product for a covariance diagonal in the eigenbasis; the case $H = 0$; and the existence and positivity of a water level, and the optimality and total power of the water-filling allocation. A good expansion adds pages, on settled sources at exact locators, for what no page states:

- that the level $\mu$ is unique, which the statement asserts. No source read proves it: Polyanskiy and Wu write that the level "is determined by" the power equation (lecture notes, p. 179), and Boyd and Vandenberghe state uniqueness for their scaled problem (Example 5.2, p. 245);
- the elementary steps that join the pages: $\det(I + R^{-1} H K H^{\mathsf T}) = \det(R + H K H^{\mathsf T}) / \det R$, which relates the statement's determinant to the linked pages' ratio; the input $\mathcal{N}(0, K^{\ast})$ meets the [power constraint](../../information-inequalities/gaussian-channels-and-kl-divergence/linear-gaussian-joint-law/power-constraint.md), whose integral of $\lVert x \rVert^2$ is a lower integral, from $\int \lVert x \rVert^2 \, d\mathcal{N}(0, K^{\ast}) = \operatorname{tr} K^{\ast} = P$, which the linked quadratic-moment page gives as an ordinary integral; the powers $p_i = (V^{\mathsf T} K V)_{ii}$ sum to $\operatorname{tr} K$; the covariance $K^{\ast}$ is positive semidefinite with trace $P$; some $\sigma_i$ is positive when $H \ne 0$, and all vanish when $H = 0$; and $1 + \sigma (\mu - 1/\sigma)^{+} = \max(\mu \sigma, 1)$, which gives the value $\sum_i \tfrac12 \log^{+}(\mu \sigma_i)$. Polyanskiy and Wu state that value for parallel channels, in terms of their noise variances (Theorem 17.7, lecture notes, p. 179; the book's Theorem 20.14, p. 402 of the prepublication copy), and Telatar the value $\sum_i (\ln(\mu \lambda_i))^{+}$ for the complex channel (Section 3.1, p. 6 of the preprint copy).

No settled source read states the node in this form. El Gamal and Kim state it for a real gain matrix $G$ and noise covariance $K_Z \succ 0$, which they reduce to $K_Z = I_r$ by multiplying the output by $K_Z^{-1/2}$, with the maximum of $\tfrac12 \log \lvert G K_X G^{\mathsf T} + I_r \rvert$ (Theorem 1, pp. 10-3 to 10-4) evaluated by water-filling over the singular values of $G$ (pp. 10-4 to 10-5), without the $\log^{+}$ form; Telatar states the complex analogue with $\mathbb{E}[nn^{\dagger}] = I_r$ (Section 3). Operational coding theorems and fading channels are separate nodes.

## Sources

- E. Telatar, Capacity of multi-antenna Gaussian channels, *European Transactions on Telecommunications* 10 (1999) 585-595; read in the author's preprint copy, Section 3, pp. 5–8. <http://pfister.ee.duke.edu/courses/ecen647/papers/Telatar-ett99.pdf>
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd edition, Wiley, 2006, for parallel Gaussian channels.
- A. El Gamal and Y.-H. Kim, *Lecture notes on network information theory*, arXiv:1001.3404v4 [cs.IT], 2010, Lecture Notes 10 (Gaussian vector channels), with the notes' page labels 10-2 to 10-5 and 10-11. <https://arxiv.org/abs/1001.3404v4>
- Y. Polyanskiy and Y. Wu, *Lecture notes on information theory*, MIT 6.441, Spring 2016, MIT OpenCourseWare, Section 17.3.2, Theorem 17.7, pp. 179–180. <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>
- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University Press, 2025, [doi:10.1017/9781108966351](https://doi.org/10.1017/9781108966351), Section 20.4, Theorem 20.14; read in the authors' prepublication copy, p. 402. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
- S. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004, Section 5.5.3, p. 244, and Example 5.2, pp. 245–246; read in the authors' copy. <https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Mathlib/Analysis/Matrix/Spectrum.lean`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Matrix/Spectrum.lean): `Matrix.IsHermitian.spectral_theorem`.
