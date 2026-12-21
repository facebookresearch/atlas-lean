# Weighted minimum-norm estimate (MNE) via Tikhonov regularization

The weighted minimum-norm estimate resolves EEG/MEG lead-field underdetermination by minimizing a noise-whitened data-misfit term plus a Tikhonov quadratic penalty on source current energy.

**Definition.** Let $L \in \mathbb{R}^{m \times p}$ be a discrete lead-field matrix, $y \in \mathbb{R}^m$ a sensor measurement, $C \in \mathbb{R}^{m \times m}$ a symmetric positive-definite noise covariance matrix ($C \succ 0$), $R \in \mathbb{R}^{p \times p}$ a symmetric positive-definite source covariance prior ($R \succ 0$), and $\lambda > 0$ a regularization parameter. The **weighted minimum-norm estimate (MNE)** is the minimizer

$$
\hat{q}_{\mathrm{MNE}}(y) = \arg\min_{q \in \mathbb{R}^p} \Bigl\{\bigl\|C^{-1/2}(y - L q)\bigr\|_2^2 + \lambda\,\bigl\|R^{-1/2} q\bigr\|_2^2\Bigr\}.
$$

Equivalently, setting $\tilde{q} = R^{-1/2} q$, $\tilde{y} = C^{-1/2} y$, and $\tilde{L} = C^{-1/2} L R^{1/2}$, $\tilde{q}_{\mathrm{MNE}}$ minimizes the standard Tikhonov functional $\|\tilde{L}\tilde{q} - \tilde{y}\|_2^2 + \lambda\|\tilde{q}\|_2^2$. The **canonical unweighted MNE** takes $R = I_p$ and $C = I_m$.

## Depends on

- [Discrete EEG/MEG lead-field gain matrix and linear observation model](discrete-lead-field-operator-and-gain-matrix.md)
- [Tikhonov functional](../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/tikhonov-functional.md)

## Proof depends on

- [Discrete EEG/MEG lead-field gain matrix and linear observation model](discrete-lead-field-operator-and-gain-matrix.md)
- [Tikhonov functional](../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/tikhonov-regularization/tikhonov-functional.md)

## Sources

- M. S. Hämäläinen and R. J. Ilmoniemi, "Interpreting magnetic fields of the brain: minimum norm estimates", *Medical & Biological Engineering & Computing* 32(1) (1994), 35–42, [doi:10.1007/BF02512476](https://doi.org/10.1007/BF02512476).
- A. M. Dale and M. I. Sereno, "Improved localization of cortical activity by combining EEG and MEG with MRI cortical surface reconstruction: A linear approach", *Journal of Cognitive Neuroscience* 5(2) (1993), 162–176, [doi:10.1162/jocn.1993.5.2.162](https://doi.org/10.1162/jocn.1993.5.2.162).
