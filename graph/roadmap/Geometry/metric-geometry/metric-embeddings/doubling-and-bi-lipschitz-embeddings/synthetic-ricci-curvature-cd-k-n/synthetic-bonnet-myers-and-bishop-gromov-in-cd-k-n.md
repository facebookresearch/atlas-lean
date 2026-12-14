# Synthetic Bonnet–Myers and Bishop–Gromov theorems in CD(K, N) spaces

Every metric measure space satisfying $\mathrm{CD}(K, N)$ with finite dimension parameter $N \in (1, \infty)$ obeys the synthetic Bishop–Gromov measure-growth monotonicity, and when $K > 0$ obeys the sharp synthetic Bonnet–Myers diameter bound $\pi\sqrt{(N - 1)/K}$ on $\operatorname{supp}\mathfrak{m}$.

Let $(X, d, \mathfrak{m})$ be a metric measure space satisfying $\mathrm{CD}(K, N)$ for $K \in \mathbb{R}$ and finite $N \in (1, \infty)$, and put $X_0 = \operatorname{supp}(\mathfrak{m})$.

**Synthetic Bishop–Gromov volume growth.** Define $\operatorname{sn}_\kappa(t)$ to be $\sin(\sqrt{\kappa}t)/\sqrt{\kappa}$ for $\kappa > 0$, $t$ for $\kappa = 0$, and $\sinh(\sqrt{-\kappa}t)/\sqrt{-\kappa}$ for $\kappa < 0$. For every $p \in X_0$, put $V_{K, N}(r) = \int_0^r \operatorname{sn}_{K/(N-1)}(t)^{N-1}\,dt$ (with $r \le \pi\sqrt{(N-1)/K}$ when $K > 0$). Then for all $0 < r_1 \le r_2$,

$$\frac{\mathfrak{m}(\overline{B}(p, r_2))}{V_{K, N}(r_2)} \le \frac{\mathfrak{m}(\overline{B}(p, r_1))}{V_{K, N}(r_1)}.$$

**Synthetic Bonnet–Myers diameter bound.** If $K > 0$ and $N \in (1, \infty)$, then $X_0$ is compact and

$$\operatorname{diam}(X_0, d) \le \pi\sqrt{\frac{N - 1}{K}}.$$

When $X = M$ is a smooth $n$-dimensional Riemannian manifold with $\operatorname{Ric}_g \ge K g = (n - 1)K_{\min} g$ and $N = n$, this recovers the exact Riemannian Bonnet–Myers bound $\pi / \sqrt{K_{\min}}$ and Bishop–Gromov volume comparison.

## Depends on

- [Lott–Sturm–Villani curvature-dimension condition CD(K, N) and RCD(K, N)](lott-sturm-villani-cd-k-n-condition.md)

## Proof depends on

- [Lott–Sturm–Villani curvature-dimension condition CD(K, N) and RCD(K, N)](lott-sturm-villani-cd-k-n-condition.md)
- [Boltzmann and Rényi entropies and Lott–Sturm–Villani distortion coefficients](renyi-entropy-and-distortion-coefficients.md)

## Sources

- K.-T. Sturm, [*On the geometry of metric measure spaces. II*](https://doi.org/10.1007/s11511-006-0003-7), Acta Math. 196 (2006), 133–177, Theorem 2.3 and Corollary 2.6.
- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer Grundlehren 338, 2009, Ch. 30, Theorem 30.11 and Corollary 30.14.
