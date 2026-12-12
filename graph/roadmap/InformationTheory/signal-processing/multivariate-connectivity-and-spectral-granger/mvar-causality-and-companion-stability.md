# Stability and causal moving-average representation of MVAR(p)

An $\mathrm{MVAR}(p)$ recursion admits a unique weakly stationary causal solution with absolutely summable impulse matrices if and only if its characteristic polynomial determinant has no roots in the closed unit disc, equivalently companion spectral radius strictly less than one.

**Theorem.** Let $A_1, \dots, A_p \in \mathbb{R}^{d \times d}$, $A(z) = I_d - \sum_{k=1}^p A_k z^k$, companion matrix $\mathbf{A} \in \mathbb{R}^{dp \times dp}$, and white noise $\{\varepsilon_t\}$ with covariance $\Sigma \succ 0$. The following three conditions are equivalent:

1. **Reverse characteristic root condition:** $\det A(z) \ne 0$ for every $z \in \mathbb{C}$ with $|z| \le 1$.
2. **Companion spectral radius condition:** $\rho(\mathbf{A}) = \max\{|\lambda| : \lambda \in \operatorname{spec}(\mathbf{A})\} < 1$.
3. **Unique causal stationary $\mathrm{MA}(\infty)$ solution:** The recursion $X_t = \sum_{k=1}^p A_k X_{t-k} + \varepsilon_t$ has a unique mean-square convergent weakly stationary causal solution

$$
X_t = \sum_{j=0}^{\infty} \Phi_j \varepsilon_{t-j}, \qquad \Phi_0 = I_d, \quad \sum_{j=0}^{\infty} \|\Phi_j\| < \infty,
$$

where $\Phi_j$ is the upper-left $d \times d$ block of $\mathbf{A}^j$ and $\Phi(z) = \sum_{j=0}^{\infty} \Phi_j z^j = A(z)^{-1}$ converges absolutely on an open disc $|z| < 1 + \delta$ ($\delta > 0$).

**Proof sketch.** Computing the block determinant of $I_{dp} - z\mathbf{A}$ yields $\det(I_{dp} - z\mathbf{A}) = \det A(z)$, so the nonzero eigenvalues of $\mathbf{A}$ are precisely the reciprocals of the roots of $\det A(z) = 0$; hence $\det A(z) \ne 0$ for $|z| \le 1$ iff $\rho(\mathbf{A}) < 1$. By Gelfand's formula, $\rho(\mathbf{A}) < 1$ implies $\|\mathbf{A}^j\| \le C r^j$ for some $r \in (\rho(\mathbf{A}), 1)$, yielding absolute summability of $\Phi_j$, mean-square convergence of $\sum_{j=0}^\infty \Phi_j \varepsilon_{t-j}$, and uniqueness of any bounded-variance causal solution.

## Depends on

- [Multivariate autoregressive MVAR(p) process and companion matrix](multivariate-autoregressive-process.md)

## Proof depends on

- [Multivariate autoregressive MVAR(p) process and companion matrix](multivariate-autoregressive-process.md)
- [Bounded-input bounded-output stability of discrete-time convolution with a summable kernel](../signals-and-linear-time-invariant-systems/bounded-input-bounded-output-stability-of-discrete-time-convolution.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005, Proposition 2.1 and Section 2.1.2, [doi:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1).
- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, Theorem 11.3.1, [doi:10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4).
