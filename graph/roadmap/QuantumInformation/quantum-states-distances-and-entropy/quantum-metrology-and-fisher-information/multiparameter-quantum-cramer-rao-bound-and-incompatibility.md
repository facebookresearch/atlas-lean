# Multiparameter quantum Cramér–Rao bound

For a smooth $p$-parameter family $\rho_{\boldsymbol{\theta}}$ with SLD Fisher matrix $[F_Q]_{jk} = \frac{1}{2}\operatorname{Tr}(\rho_{\boldsymbol{\theta}}\{L_j, L_k\})$, every locally unbiased estimator from $M$ copies obeys $\operatorname{Cov}(\hat{\boldsymbol{\theta}}) \succeq (M F_Q)^{-1}$ in Loewner order.

Let $\boldsymbol{\theta} = (\theta_1, \dots, \theta_p) \in U \subseteq \mathbb{R}^p$ ($p \ge 1$, open $U$) parameterize a $C^1$ family of density operators $\rho_{\boldsymbol{\theta}}$ on a positive finite-dimensional Hilbert space $\mathcal{H}$ with Hermitian SLD operators $L_1, \dots, L_p$ solving $\partial_{\theta_j} \rho_{\boldsymbol{\theta}} = \frac{1}{2}(\rho_{\boldsymbol{\theta}} L_j + L_j \rho_{\boldsymbol{\theta}})$. Define the real symmetric *quantum Fisher information matrix* $F_Q(\rho_{\boldsymbol{\theta}}) \in M_p(\mathbb{R})$ by

$$
\bigl[F_Q(\rho_{\boldsymbol{\theta}})\bigr]_{jk} = \frac{1}{2}\operatorname{Tr}\bigl(\rho_{\boldsymbol{\theta}}(L_j L_k + L_k L_j)\bigr) = \operatorname{Re}\operatorname{Tr}\bigl(\rho_{\boldsymbol{\theta}} L_j L_k\bigr).
$$

(Helstrom 1976) Suppose $F_Q(\rho_{\boldsymbol{\theta}}) > 0$ is invertible. For every integer $M \ge 1$, every POVM on $\mathcal{H}^{\otimes M}$, and every locally unbiased estimator $\hat{\boldsymbol{\theta}}$ ($\mathbb{E}[\hat{\theta}_j] = \theta_j$ and $\partial_{\theta_k}\mathbb{E}[\hat{\theta}_j] = \delta_{jk}$), the covariance matrix satisfies the Loewner-order bound

$$
\operatorname{Cov}_{\boldsymbol{\theta}}(\hat{\boldsymbol{\theta}}) \succeq \frac{1}{M}\, F_Q(\rho_{\boldsymbol{\theta}})^{-1}.
$$

## Proof sketch

For any nonzero vector $\mathbf{c} \in \mathbb{R}^p$, applying the single-parameter Braunstein–Caves inequality to the directional derivative $\sum_j c_j \partial_{\theta_j}$ on $\rho_{\boldsymbol{\theta}}^{\otimes M}$ gives $\mathbf{c}^T F_{\mathrm{cl}}^{(M)} \mathbf{c} \le \mathbf{c}^T (M F_Q) \mathbf{c}$, so $F_{\mathrm{cl}}^{(M)} \preceq M F_Q$ in Loewner order. Inverting positive definite matrices and applying the classical multiparameter Cramér–Rao bound yields $\operatorname{Cov}(\hat{\boldsymbol{\theta}}) \succeq (F_{\mathrm{cl}}^{(M)})^{-1} \succeq (M F_Q)^{-1}$.

## Depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Proof depends on

- [Single-parameter quantum Cramér–Rao bound](single-parameter-quantum-cramer-rao-bound.md)
- [Cramér–Rao inequality for a real estimand of a vector parameter](../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/fisher-information-and-the-cram-r-rao-bound/cramer-rao-multiparameter.md)

## Sources

- C. W. Helstrom, *Quantum Detection and Estimation Theory*, Academic Press, 1976, Chapter VIII, Section 4.
