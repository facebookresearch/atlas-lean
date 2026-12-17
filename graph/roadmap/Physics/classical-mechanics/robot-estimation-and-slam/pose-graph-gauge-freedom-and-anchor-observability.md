# Pose-graph gauge freedom and anchor observability

For a connected relative pose-graph SLAM problem on $\mathrm{SE}(d)^n$ ($d \in \{2, 3\}$), global left-multiplication symmetry creates a $\frac{d(d+1)}{2}$-dimensional gauge nullspace in the Gauss–Newton Hessian, and anchoring one vertex pose eliminates this nullspace and restores positive definiteness at exact zero-residual configurations.

Let $\mathcal{G} = (\mathcal{V}, \mathcal{E})$ be a weakly connected directed graph on $n \ge 1$ vertices with pose variables $X = (X_1, \dots, X_n) \in \mathrm{SE}(d)^n$ ($d \in \{2, 3\}$, Lie-algebra dimension $p = d(d+1)/2$), relative measurements $\tilde Z_{ij} \in \mathrm{SE}(d)$, positive-definite edge precisions $\Omega_{ij} \succ 0$, and relative residual $e_{ij}(X_i, X_j) = \log(\tilde Z_{ij}^{-1} X_i^{-1} X_j)^\vee$.

1. **Global gauge invariance and Hessian degeneracy.** For every $g \in \mathrm{SE}(d)$ and every edge $(i, j) \in \mathcal{E}$, $(g X_i)^{-1}(g X_j) = X_i^{-1} X_j$, so $F(g X_1, \dots, g X_n) = F(X_1, \dots, X_n)$. Consequently, at every pose configuration $X$ where $\log_{\mathrm{SE}(d)}$ is differentiable at $\tilde Z_{ij}^{-1} X_i^{-1} X_j$, the $p$-dimensional gauge tangent subspace

    $$
    \mathcal{N}_{\mathrm{gauge}}(X) = \Big\{ \big(\mathrm{Ad}_{X_1^{-1}}\eta,\, \dots,\, \mathrm{Ad}_{X_n^{-1}}\eta\big) : \eta \in \mathbb{R}^p \Big\} \subseteq \mathbb{R}^{np}
    $$

    lies in $\ker J(X) = \ker H(X)$, so $\dim \ker H(X) \ge p$ (more generally, $\ge c p$ on a graph with $c$ connected components).

2. **Anchor rank restoration.** Suppose $X^\star \in \mathrm{SE}(d)^n$ is an exact zero-residual configuration ($\tilde Z_{ij} = (X_i^\star)^{-1} X_j^\star$ for all $(i, j) \in \mathcal{E}$) on the connected graph $\mathcal{G}$. Then $\ker H(X^\star) = \mathcal{N}_{\mathrm{gauge}}(X^\star)$ has dimension exactly $p$, and fixing (anchoring) one vertex pose $X_1 = X_1^\star$ ($\delta\xi_1 = 0$) makes the reduced $(n - 1)p \times (n - 1)p$ Gauss–Newton Hessian $H_{\mathrm{red}}(X^\star)$ strictly symmetric positive definite.

**Proof.** Differentiating left invariance $e_{ij}(g_\varepsilon X_i, g_\varepsilon X_j) = e_{ij}(X_i, X_j)$ for $g_\varepsilon = e^{\varepsilon\eta^\wedge}$ at $\varepsilon = 0$ and using

$$
e^{\varepsilon \eta^\wedge} X_i = X_i \exp\big(\varepsilon (\mathrm{Ad}_{X_i^{-1}}\eta)^\wedge\big)
$$

shows $J_{ij}(X)$ annihilates $(\mathrm{Ad}_{X_i^{-1}}\eta, \mathrm{Ad}_{X_j^{-1}}\eta)$ for every $\eta \in \mathbb{R}^p$; since $\mathrm{Ad}_{X_i^{-1}}$ is invertible, $\dim \mathcal{N}_{\mathrm{gauge}}(X) = p$, proving part 1. For part 2, at a zero-residual state $\tilde Z_{ij}^{-1} (X_i^\star)^{-1} X_j^\star = I$, differentiating $\tilde Z_{ij}^{-1} X_i^{-1} X_j$ at the zero-residual point gives

$$
J_{ij}\delta\xi = \delta\xi_j - \mathrm{Ad}_{(X_j^\star)^{-1} X_i^\star}\delta\xi_i.
$$

Setting $\eta_i = \mathrm{Ad}_{X_i^\star}\delta\xi_i$, the condition $\delta\xi \in \ker H(X^\star)$ (equivalently $J_{ij}\delta\xi = 0$ for all $(i, j) \in \mathcal{E}$ because $\Omega_{ij} \succ 0$) becomes $\eta_j = \eta_i$ along every edge. Since $\mathcal{G}$ is connected, all $\eta_i$ equal a single $\eta \in \mathbb{R}^p$, proving $\ker H(X^\star) = \mathcal{N}_{\mathrm{gauge}}(X^\star)$. Setting $\delta\xi_1 = 0$ forces $\eta = \mathrm{Ad}_{X_1^\star}\delta\xi_1 = 0$, hence $\delta\xi = 0$, so $H_{\mathrm{red}}(X^\star) \succ 0$.

## Depends on

- [Factor-graph MAP estimation and on-manifold pose-graph nonlinear least squares](factor-graph-map-estimation-and-pose-graph-nls.md)
- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Proof depends on

- [Factor-graph MAP estimation and on-manifold pose-graph nonlinear least squares](factor-graph-map-estimation-and-pose-graph-nls.md)
- [The space Jacobian of the product-of-exponentials formula](../robot-kinematics/the-space-jacobian-of-the-product-of-exponentials-formula.md)

## Sources

- G. Grisetti, R. Kümmerle, C. Stachniss, and W. Burgard, *A Tutorial on Graph-Based SLAM*, IEEE Intelligent Transportation Systems Magazine 2(4) (2010), 31–43, [doi:10.1109/mits.2010.939925](https://doi.org/10.1109/mits.2010.939925), gauge freedom and anchoring in graph-based SLAM.
- F. Dellaert and M. Kaess, *Factor Graphs for Robot Perception*, Foundations and Trends in Robotics 6(1–2) (2017), 1–139, [doi:10.1561/2300000043](https://doi.org/10.1561/2300000043), gauge freedom and rank deficiency in pose graphs.
