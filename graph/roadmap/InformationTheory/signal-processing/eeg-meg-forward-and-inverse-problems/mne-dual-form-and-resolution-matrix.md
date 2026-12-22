# Primal–dual MNE inverse equivalence, resolution matrix, and depth bias

The unique weighted MNE Tikhonov minimizer admits an equivalent $m \times m$ sensor-space dual inverse formula, whose unweighted resolution matrix is positive semidefinite with diagonal entries vanishing for deep weak-lead-field sources.

**Theorem.** Let $L \in \mathbb{R}^{m \times p}$, $C \succ 0$ ($m \times m$), $R \succ 0$ ($p \times p$), and $\lambda > 0$. Then:

1. **Unique minimizer and primal–dual equivalence:** Both $L^{\mathsf{T}} C^{-1} L + \lambda R^{-1}$ and $L R L^{\mathsf{T}} + \lambda C$ are symmetric positive definite, and the unique MNE minimizer is $\hat{q}_{\mathrm{MNE}}(y) = W_{\mathrm{MNE}} y$ where

$$
W_{\mathrm{MNE}} = \bigl(L^{\mathsf{T}} C^{-1} L + \lambda R^{-1}\bigr)^{-1} L^{\mathsf{T}} C^{-1} = R L^{\mathsf{T}} \bigl(L R L^{\mathsf{T}} + \lambda C\bigr)^{-1}.
$$

2. **Resolution matrix and depth bias (unweighted case $R = I_p, C = I_m$):** Put $S_y = L L^{\mathsf{T}} + \lambda I_m \succ 0$. The noiseless resolution matrix $K = W_{\mathrm{MNE}} L = L^{\mathsf{T}} S_y^{-1} L$ is symmetric positive semidefinite with all eigenvalues in $[0, 1)$, and for a unit dipole at site $i$ with lead-field column $l_i$, the reconstructed amplitude at site $i$ is $K_{ii} = l_i^{\mathsf{T}} S_y^{-1} l_i \le \|l_i\|_2^2 / \lambda$. Furthermore, comparing a deep source with nonzero lead-field column $l_i \ne 0$ against a superficial source $l_j = \alpha l_i$ ($\alpha > 1$), the unweighted MNE estimate under a nonzero single dipole at $i$ satisfies $|\hat{q}_j| = \alpha |\hat{q}_i| > |\hat{q}_i|$, exhibiting systematic superficial depth bias.

**Proof sketch.** Under the whitened change of variables $\tilde{L} = C^{-1/2} L R^{1/2}$, existence and uniqueness of the Tikhonov minimizer and its normal equations yield the primal form. Multiplying the algebraic identity $\bigl(L^{\mathsf{T}} C^{-1} L + \lambda R^{-1}\bigr) R L^{\mathsf{T}} = L^{\mathsf{T}} C^{-1} \bigl(L R L^{\mathsf{T}} + \lambda C\bigr)$ on the left by $(L^{\mathsf{T}} C^{-1} L + \lambda R^{-1})^{-1}$ and on the right by $(L R L^{\mathsf{T}} + \lambda C)^{-1}$ establishes the dual form. For $R = I_p, C = I_m$, if $L = U \Sigma V^{\mathsf{T}}$ is an SVD, the eigenvalues of $K$ are $\sigma_r^2 / (\sigma_r^2 + \lambda) \in [0, 1)$, and $\lambda_{\min}(S_y) \ge \lambda$ gives $l_i^{\mathsf{T}} S_y^{-1} l_i \le \|l_i\|_2^2 / \lambda$.

## Depends on

- [Weighted minimum-norm estimate (MNE) via Tikhonov regularization](minimum-norm-estimate-and-tikhonov-inverse.md)

## Proof depends on

- [Weighted minimum-norm estimate (MNE) via Tikhonov regularization](minimum-norm-estimate-and-tikhonov-inverse.md)
- [Existence and uniqueness of the Tikhonov minimizer](../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/exists-unique-tikhonov-minimizer.md)
- [Tikhonov minimizers solve the normal equations](../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/eq-of-is-min-on-tikhonov-functional.md)

## Sources

- M. S. Hämäläinen and R. J. Ilmoniemi, "Interpreting magnetic fields of the brain: minimum norm estimates", *Medical & Biological Engineering & Computing* 32(1) (1994), 35–42, [doi:10.1007/BF02512476](https://doi.org/10.1007/BF02512476).
- S. Baillet, J. C. Mosher and R. M. Leahy, "Electromagnetic brain mapping", *IEEE Signal Processing Magazine* 18(6) (2001), 14–30, Section III.B, [doi:10.1109/79.962275](https://doi.org/10.1109/79.962275).
- R. D. Pascual-Marqui, "Standardized low-resolution brain electromagnetic tomography (sLORETA): technical details", *Methods and Findings in Experimental and Clinical Pharmacology* 24(Suppl. D) (2002), 5–12, Section 2.
