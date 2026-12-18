# Unscented transform and second-order moment accuracy

Propagating $2n + 1$ symmetrically placed sigma points with scaling parameter $\kappa$ ($n + \kappa > 0$) through a smooth nonlinear map $y = g(x)$ reproduces the exact transformed mean for all quadratic maps (and through third order for symmetric distributions) and matches the transformed covariance through second order.

Let $x \in \mathbb{R}^n$ be a random vector with mean $\bar x \in \mathbb{R}^n$, symmetric positive-definite covariance $P = L L^\top \in \mathbb{R}^{n \times n}$ ($L$ a square-root factor with columns $L_1, \dots, L_n$), and symmetric distribution around $\bar x$ (so all odd central moments vanish). Fix a scaling parameter $\kappa \in \mathbb{R}$ with $n + \kappa > 0$, define the $2n + 1$ **sigma points** and **weights**:

$$
\mathcal{X}_0 = \bar x, \qquad \mathcal{X}_i = \bar x + \sqrt{n + \kappa}\, L_i, \qquad \mathcal{X}_{n+i} = \bar x - \sqrt{n + \kappa}\, L_i \quad (1 \le i \le n),
$$

$$
W_0 = \frac{\kappa}{n + \kappa}, \qquad W_i = W_{n+i} = \frac{1}{2(n + \kappa)} \quad (1 \le i \le n),
$$

and for a smooth map $g : \mathbb{R}^n \to \mathbb{R}^m$, set $\mathcal{Y}_j = g(\mathcal{X}_j)$ and form

$$
\hat y = \sum_{j=0}^{2n} W_j \mathcal{Y}_j, \qquad \hat P_{yy} = \sum_{j=0}^{2n} W_j (\mathcal{Y}_j - \hat y)(\mathcal{Y}_j - \hat y)^\top.
$$

**Theorem (Julier–Uhlmann, 2004).**

1. **Exact input moment matching.** The sigma-point weights sum to $1$, match the exact mean $\bar x$ and covariance $P$,

    $$
    \sum_{j=0}^{2n} W_j (\mathcal{X}_j - \bar x)(\mathcal{X}_j - \bar x)^\top = P,
    $$

    and all odd central sample moments of $\{\mathcal{X}_j\}$ vanish.

2. **Higher-order nonlinear moment accuracy.** For every analytic (or $C^4$) map $g : \mathbb{R}^n \to \mathbb{R}^m$, the unscented mean $\hat y$ agrees with the true expectation $\mathbb{E}[g(x)]$ through all Taylor terms of order $3$ (in particular, $\hat y = \mathbb{E}[g(x)]$ identically for every quadratic map $g$, whereas first-order linearization $g(\bar x)$ commits a second-order bias with $r$-th component $\frac{1}{2}\operatorname{tr}(\nabla^2 g_r(\bar x) P)$), and $\hat P_{yy}$ agrees with $\operatorname{Cov}(g(x))$ through all second-order Taylor terms (with fourth-order kurtosis errors only in the $O(\delta^4)$ remainder, where setting $n + \kappa = 3$ matches the per-axis fourth Gaussian moments).

**Proof.** Direct summation gives $\sum_j W_j = \frac{\kappa}{n+\kappa} + \frac{n}{n+\kappa} = 1$, symmetry cancels all odd central moments, and

$$
\sum_{j=0}^{2n} W_j (\mathcal{X}_j - \bar x)(\mathcal{X}_j - \bar x)^\top = \sum_{i=1}^n L_i L_i^\top = L L^\top = P,
$$

proving part 1. Expanding $g(\bar x + \delta)$ to third order,

$$
g(\bar x + \delta) = g(\bar x) + D g(\bar x)\delta + \frac{1}{2} D^2 g(\bar x)[\delta, \delta] + \frac{1}{6} D^3 g(\bar x)[\delta, \delta, \delta] + R_4(\delta),
$$

and taking weighted averages over $\{\mathcal{X}_j\}$ matches the true expectation of every term up to order $3$ because the first three central moments match identically; expanding $(\mathcal{Y}_j - \hat y)(\mathcal{Y}_j - \hat y)^\top$ similarly matches the linear-term covariance $D g(\bar x) P D g(\bar x)^\top$ (order $2$ in $\delta$) and vanishes on the third-order cross terms by symmetry.

## Depends on

- [Existence and uniqueness of the Cholesky factorization](../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md)
- [Extended Kalman filter recursion for nonlinear state-space models](extended-kalman-filter-recursion-on-nonlinear-systems.md)

## Proof depends on

- [Existence and uniqueness of the Cholesky factorization](../../../LinearAlgebra/matrix-decompositions/linear-systems-and-gaussian-elimination/cholesky-factorization/existence-and-uniqueness-of-the-cholesky-factorization.md)

## Sources

- S. J. Julier and J. K. Uhlmann, *Unscented Filtering and Nonlinear Estimation*, Proceedings of the IEEE 92(3) (2004), 401–422, [doi:10.1109/JPROC.2003.823141](https://doi.org/10.1109/JPROC.2003.823141), unscented transform and Taylor moment accuracy.
- T. D. Barfoot, *State Estimation for Robotics*, Cambridge University Press, 2017, [doi:10.1017/9781316671528](https://doi.org/10.1017/9781316671528), Chapter 4, Section 4.2.9, Sigmapoint Kalman filter, pp. 118–123.
