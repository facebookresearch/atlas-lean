# sLORETA standardized minimum-norm inverse statistic

Standardized low-resolution brain electromagnetic tomography (sLORETA) normalizes the unweighted MNE estimate at each cortical site by its diagonal block of the model-implied total estimator covariance (the resolution matrix).

**Definition (Pascual-Marqui 2002, MEG form).** This is the form of Pascual-Marqui's definition with the identity in place of his EEG average-reference matrix $H$, the form he gives for MEG. Let $L = [L_1, \dots, L_{N_s}] \in \mathbb{R}^{m \times (k N_s)}$ be a discrete lead-field matrix ($k = 1$ for fixed orientation or $k = 3$ for free 3D dipole orientation at each site $i \in \{1, \dots, N_s\}$), let $\lambda > 0$, and put $S_y = L L^{\mathsf{T}} + \lambda I_m \succ 0$. Let $\hat{q} = W_{\mathrm{MNE}} y = L^{\mathsf{T}} S_y^{-1} y$ be the unweighted MNE estimate partitioned into site blocks $\hat{q}_i = L_i^{\mathsf{T}} S_y^{-1} y \in \mathbb{R}^k$. Under unit isotropic source prior $\operatorname{Cov}(q) = I$ and noise covariance $\lambda I_m$, the total covariance of $\hat{q}$ equals the resolution matrix:

$$
S_{\hat{q}} = W_{\mathrm{MNE}}\,S_y\,W_{\mathrm{MNE}}^{\mathsf{T}} = L^{\mathsf{T}} S_y^{-1} L = K,
$$

with $k \times k$ diagonal block $K_{ii} = L_i^{\mathsf{T}} S_y^{-1} L_i$. Whenever $L_i$ has full column rank $k$ (so $K_{ii} \succ 0$ is invertible), the **sLORETA standardized localization score** at site $i$ is

$$
F_i^{\mathrm{sLORETA}}(y) = \hat{q}_i^{\mathsf{T}}\,K_{ii}^{-1}\,\hat{q}_i = y^{\mathsf{T}} S_y^{-1} L_i \bigl(L_i^{\mathsf{T}} S_y^{-1} L_i\bigr)^{-1} L_i^{\mathsf{T}} S_y^{-1} y.
$$

In the scalar fixed-orientation case ($k = 1$, nonzero lead-field column $l_i$), this simplifies to $F_i^{\mathrm{sLORETA}}(y) = \hat{q}_i^2 / (l_i^{\mathsf{T}} S_y^{-1} l_i)$.

## Depends on

- [Primal–dual MNE inverse equivalence, resolution matrix, and depth bias](mne-dual-form-and-resolution-matrix.md)

## Proof depends on

- [Primal–dual MNE inverse equivalence, resolution matrix, and depth bias](mne-dual-form-and-resolution-matrix.md)

## Sources

- R. D. Pascual-Marqui, "Standardized low-resolution brain electromagnetic tomography (sLORETA): technical details", *Methods and Findings in Experimental and Clinical Pharmacology* 24(Suppl. D) (2002), 5–12, Method: Case 1, Eqs. 10–17 and 20, and Case 3 (MEG).
- K. Sekihara, M. Sahani and S. S. Nagarajan, "Localization bias and spatial resolution of adaptive and non-adaptive spatial filters for MEG source reconstruction", *NeuroImage* 25(4) (2005), 1056–1067, Eq. (6), [doi:10.1016/j.neuroimage.2004.11.051](https://doi.org/10.1016/j.neuroimage.2004.11.051).
