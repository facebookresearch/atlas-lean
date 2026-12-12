# Closed-form LCMV beamformer weights and spatial output variance

For any positive-definite sensor covariance and full-column-rank target lead field, the LCMV optimization problem has a unique closed-form global minimizer whose minimum output covariance is $(L_r^{\mathsf{T}} C_y^{-1} L_r)^{-1}$.

**Theorem (Van Veen et al. 1997).** Let $C_y \in \mathbb{R}^{m \times m}$ be symmetric positive definite ($C_y \succ 0$) and let $L_r \in \mathbb{R}^{m \times k}$ ($1 \le k \le m$) have full column rank $k$. Then $L_r^{\mathsf{T}} C_y^{-1} L_r \succ 0$ is invertible, and the LCMV problem has the unique global minimizer

$$
W_r^* = C_y^{-1} L_r \bigl(L_r^{\mathsf{T}} C_y^{-1} L_r\bigr)^{-1}.
$$

Its minimum output covariance matrix and minimum total output variance are

$$
\operatorname{Var}(W_r^{*\mathsf{T}} y) = W_r^{*\mathsf{T}} C_y W_r^* = \bigl(L_r^{\mathsf{T}} C_y^{-1} L_r\bigr)^{-1}, \qquad \operatorname{tr}\bigl(W_r^{*\mathsf{T}} C_y W_r^*\bigr) = \operatorname{tr}\!\left(\bigl(L_r^{\mathsf{T}} C_y^{-1} L_r\bigr)^{-1}\right).
$$

In the scalar case ($k = 1$, $l_r \ne 0$), $w_r^* = (C_y^{-1} l_r) / (l_r^{\mathsf{T}} C_y^{-1} l_r)$ with output variance $(l_r^{\mathsf{T}} C_y^{-1} l_r)^{-1}$.

**Proof sketch.** Since $C_y^{-1} \succ 0$ and $\ker L_r = \{0\}$, $L_r^{\mathsf{T}} C_y^{-1} L_r \succ 0$, so $W_r^*$ is well-defined and feasible ($W_r^{*\mathsf{T}} L_r = I_k$). Any feasible matrix writes $W = W_r^* + \Delta$ with $\Delta^{\mathsf{T}} L_r = 0$. Expanding gives

$$
\operatorname{tr}(W^{\mathsf{T}} C_y W) = \operatorname{tr}(W_r^{*\mathsf{T}} C_y W_r^*) + \operatorname{tr}(\Delta^{\mathsf{T}} C_y \Delta) + 2\operatorname{tr}\bigl(\Delta^{\mathsf{T}} L_r (L_r^{\mathsf{T}} C_y^{-1} L_r)^{-1}\bigr).
$$

The cross term vanishes identically because $\Delta^{\mathsf{T}} L_r = 0$, and $\operatorname{tr}(\Delta^{\mathsf{T}} C_y \Delta) > 0$ for every $\Delta \ne 0$ since $C_y \succ 0$, proving unique global optimality.

## Depends on

- [Linearly constrained minimum-variance (LCMV) spatial beamformer](lcmv-spatial-beamformer.md)

## Proof depends on

- [Linearly constrained minimum-variance (LCMV) spatial beamformer](lcmv-spatial-beamformer.md)

## Sources

- B. D. Van Veen, W. van Drongelen, M. Yuchtman and A. Suzuki, "Localization of brain electrical activity via linearly constrained minimum variance spatial filtering", *IEEE Transactions on Biomedical Engineering* 44(9) (1997), 867–880, Equations (16)–(23), [doi:10.1109/10.623056](https://doi.org/10.1109/10.623056).
- K. Sekihara and S. S. Nagarajan, *Adaptive Spatial Filters for Electromagnetic Brain Imaging*, Springer, 2008, Section 4.2, [doi:10.1007/978-3-540-79370-0](https://doi.org/10.1007/978-3-540-79370-0).
