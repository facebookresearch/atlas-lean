# Exact asymptotic error of regularized M-estimators via CGMT

Under i.i.d. Gaussian design $A \in \mathbb{R}^{m \times n}$ in the proportional regime $m / n \to \delta > 0$, the CGMT characterizes the exact asymptotic $\ell_2$ estimation error of convex regularized M-estimators via a deterministic scalar min-max saddle point.

Consider the high-dimensional linear model $y = A x_0 + z \in \mathbb{R}^m$ with i.i.d. Gaussian design entries $A_{ij} \sim \mathcal{N}(0, 1 / n)$ in the proportional asymptotic regime $m / n \to \delta \in (0, \infty)$ as $n \to \infty$, noise vector $z \in \mathbb{R}^m$, and signal $x_0 \in \mathbb{R}^n$. Given a proper closed convex loss $\mathcal{L} : \mathbb{R}^m \to \mathbb{R}$, a proper closed convex regularizer $f : \mathbb{R}^n \to \mathbb{R}$, and $\lambda > 0$, define the regularized M-estimator

$$
\hat{x} \in \arg\min_{x \in \mathbb{R}^n} \Bigl\{\mathcal{L}(y - A x) + \lambda\, f(x)\Bigr\}.
$$

For a proper closed convex function $F : \mathbb{R}^k \to \mathbb{R}$ and $\tau > 0$, let $e_F(v; \tau) := \min_x \bigl\{\frac{1}{2\tau}\|x - v\|_2^2 + F(x)\bigr\}$ denote its Moreau envelope. Assume the limiting normalized Moreau envelopes exist pointwise in probability for standard Gaussian $g \sim \mathcal{N}(0, I_m)$ and $h \sim \mathcal{N}(0, I_n)$:

$$
L(c, \tau) := \lim_{m \to \infty} \frac{1}{m}\Bigl(e_{\mathcal{L}}(c g + z; \tau) - \mathcal{L}(z)\Bigr),
\qquad
F(c, \tau) := \lim_{n \to \infty} \frac{1}{n}\Bigl(e_f(c h + x_0; \tau) - f(x_0)\Bigr)
$$

(for separable $\mathcal{L}(v) = \sum_{i=1}^m \ell(v_i)$ and $f(x) = \sum_{j=1}^n \tilde{f}(x_j)$ with empirical distributions converging to $P_Z$ and $P_X$, $L(c, \tau) = \mathbb{E}[e_\ell(c G + Z; \tau) - \ell(Z)]$ and $F(c, \tau) = \mathbb{E}[e_{\tilde{f}}(c H + X_0; \tau) - \tilde{f}(X_0)]$).

**Theorem (Master Theorem for Generalized M-Estimators; Thrampoulidis–Abbasi–Hassibi, 2018, §III, Master Theorem).** Under the regularity and coercivity assumptions of Thrampoulidis–Abbasi–Hassibi (2018), consider the convex–concave deterministic scalar min-max optimization

$$
\inf_{\alpha \ge 0,\, \tau_g > 0}\; \sup_{\beta \ge 0,\, \tau_h > 0}\; \mathcal{D}(\alpha, \tau_g, \beta, \tau_h),
\qquad
\mathcal{D}(\alpha, \tau_g, \beta, \tau_h) := \frac{\beta \tau_g}{2} + \delta\, L\Bigl(\alpha,\, \frac{\tau_g}{\beta}\Bigr) - \frac{\alpha \tau_h}{2} - \frac{\alpha \beta^2}{2 \tau_h} + \lambda\, F\Bigl(\frac{\alpha \beta}{\tau_h},\, \frac{\alpha \lambda}{\tau_h}\Bigr).
$$

If the scalar min-max problem attains a unique finite minimizing error radius $\alpha_* \ge 0$, then the normalized squared estimation error of any minimizer $\hat{x}$ converges in probability to $\alpha_*^2$:

$$
\frac{1}{n}\, \|\hat{x} - x_0\|_2^2 \;\xrightarrow{\;\mathbb{P}\;}\; \alpha_*^2 \qquad \text{as } n \to \infty.
$$

## Depends on

- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): Primary and Auxiliary bilinear Gaussian min-max formulations
- [Convex Gaussian Min-Max Theorem (CGMT)](convex-gaussian-min-max-theorem.md): Convex Gaussian Min-Max Theorem and minimizer concentration transfer
- [Moreau summary assumptions for regularized M-estimation](m-estimation-moreau-summary-assumptions.md)
- [Normalized comparison problems for regularized M-estimation](m-estimation-normalized-comparison-problems.md)
- [Scalar comparison programs for regularized M-estimation](m-estimation-scalar-comparison-programs.md)

## Proof depends on

- [Convex Gaussian Min-Max Theorem (CGMT)](convex-gaussian-min-max-theorem.md): transfer of high-probability restriction to $\{\|w\|_2 \in (\alpha_* - \varepsilon, \alpha_* + \varepsilon)\}$ from AO to PO
- [Concentration of Lipschitz functions of Gaussian variables](../../../Probability/concentration-inequalities/sub-exponential-variables-and-bernstein-s-inequa/lipschitz-concentration-std-gaussian.md): pointwise concentration of empirical Moreau envelopes around their deterministic limits $L, F$
- [Boundedness reduction for the M-estimation error](m-estimation-boundedness-reduction.md)
- [Bounded dual reformulation for regularized M-estimation](m-estimation-bounded-dual-reformulation.md)
- [CGMT transfer for the regularized M-estimation error](m-estimation-cgmt-transfer.md)
- [Scalarization of the M-estimation auxiliary optimization](m-estimation-ao-scalarization.md)
- [Convergence properties of the M-estimation auxiliary optimization](m-estimation-ao-convergence.md)
- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md)

## Expansion

- Prove that for separable $\mathcal L(v)=\sum_{i=1}^m\ell(v_i)$ and $f(x)=\sum_{j=1}^n\tilde f(x_j)$ with empirical distributions converging to $P_Z$ and $P_X$, $L(c,\tau)=\mathbb E[e_\ell(cG+Z;\tau)-\ell(Z)]$ and $F(c,\tau)=\mathbb E[e_{\tilde f}(cH+X_0;\tau)-\tilde f(X_0)]$ (Thrampoulidis–Abbasi–Hassibi, Section III).

## Sources

- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, §III (Master Theorem and Separable M-Estimators Theorem), [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720).
