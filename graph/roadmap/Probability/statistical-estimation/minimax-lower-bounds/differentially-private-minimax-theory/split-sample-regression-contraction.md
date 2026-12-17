# One-step contraction for split-sample regression when clipping is inactive

Fix $L\ge 1$ and run the clipped split-sample noisy regression update with step size $a=1/(4L)$. Let $\beta\in\mathbb R^d$ have Euclidean norm at most the projection radius $C$. At a step $0\le t<T$, suppose $\|x_i\|_2\le B$ and $|x_i^\top\beta^t-y_i|\le R$ for all $i\in I_t$, so neither design nor residual clipping changes this step. Suppose also that all eigenvalues of $\widehat\Sigma_t=b^{-1}\sum_{i\in I_t}x_ix_i^\top$ are in $[(2L)^{-1},2L]$. Set $z_t=b^{-1}\sum_{i\in I_t}(y_i-x_i^\top\beta)x_i$, and let $w_t$ be the perturbation used in this step. There exist constants $0<\rho_L<1$ and $K_L>0$, depending only on $L$, such that, for every realization satisfying these conditions,

$$
\|\beta^{t+1}-\beta\|_2^2\le \rho_L\|\beta^t-\beta\|_2^2+K_L\bigl(\|z_t\|_2^2+\|w_t\|_2^2\bigr).
$$

Here $\|\cdot\|_2$ is the Euclidean norm.

## Depends on

- [Clipped split-sample noisy gradient descent for linear regression](split-sample-noisy-regression-update.md)

## Proof depends on

None.

## Sources

- T. T. Cai, Y. Wang, and L. Zhang, *The cost of privacy: Rates of convergence for parameter estimation with differential privacy*, arXiv:1902.04495v6 (2026), Appendix A.6, proof of Theorem 4.2, one-step contraction following (A.7), pp. 40–41; revision of *The cost of privacy: Optimal rates of convergence for parameter estimation with differential privacy*, Annals of Statistics 49 (2021), 2825–2850, doi:10.1214/21-AOS2058.
