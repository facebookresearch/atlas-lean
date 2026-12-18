# Dawson–Hochberg and Iscoe support and Hausdorff dimension of super-Brownian motion

This node covers results of D. A. Dawson and K. J. Hochberg (1979), E. A. Perkins (1988, 1989) and I. Iscoe (1988) on the spatial support of super-Brownian motion $(X_t)_{t \ge 0}$ in $\mathbb{R}^d$. Write $\operatorname{supp}(X_t)$ for the closed support of $X_t$, $\varphi(r) = r^2 \log^+\log^+(1/r)$, and $\varphi\text{-}m$ for Hausdorff $\varphi$-measure. Starting from a finite compactly supported measure $X_0$ on $\mathbb{R}^d$:

1. *Compact support property* (Iscoe, 1988): For every dimension $d \ge 1$, the global range $\mathcal{R} = \overline{\bigcup_{t \ge 0} \operatorname{supp}(X_t)}$ is almost surely compact; in particular every $\operatorname{supp}(X_t)$ is compact (in sharp contrast to the strictly positive heat-kernel density of Brownian motion).
2. *Carrying dimension* (Dawson–Hochberg, 1979): For $d \ge 2$ and a fixed time $t > 0$, almost surely on $\{X_t \ne 0\}$ the measure $X_t$ is carried by a Borel set of Hausdorff dimension $2$.
3. *Exact Hausdorff measure of a carrying set* (Perkins, 1988, Theorem A): For $d \ge 3$ there are constants $0 < c \le C < \infty$, depending only on $d$ and the branching rate, such that almost surely, for every $t > 0$, $X_t$ is carried by a Borel set $A_t$ with $c\,\varphi\text{-}m(A \cap A_t) \le X_t(A) \le C\,\varphi\text{-}m(A \cap A_t)$ for all Borel sets $A$.
4. *Closed support* (Perkins, 1989): For $d \ge 3$ the same two-sided bounds hold with $A_t$ replaced by the closed support, almost surely simultaneously for all $t > 0$: $c\,\varphi\text{-}m(A \cap \operatorname{supp}(X_t)) \le X_t(A) \le C\,\varphi\text{-}m(A \cap \operatorname{supp}(X_t))$ (Theorem 1). For $d = 2$ a two-sided bound of the same form holds with slightly different gauge functions (Theorem 2). Consequently, for $d \ge 2$, almost surely for every $t > 0$, $X_t$ is singular with respect to Lebesgue measure (its closed support has Lebesgue measure zero, Corollary 1.3), and on $\{X_t \ne 0\}$ the closed support has exact Hausdorff dimension $\dim_H(\operatorname{supp}(X_t)) = 2$. In $d = 1$, by contrast, $X_t$ has a jointly continuous density (as recalled in Perkins 1989, Section 1).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Log-Laplace PDE $\partial_t u = \frac{1}{2}\Delta u - u^2$ for super-Brownian motion and construction of explicit singular radial blow-up supersolutions (Keller–Osserman bounds).
2. Proof of Iscoe's compact support property for $\operatorname{supp}(X_t)$ and the total range $\mathcal{R}$ via the singular solutions of $\frac{1}{2}\Delta u = u^2$ on exterior balls.
3. Proof of Perkins's two-sided Hausdorff-measure bounds for the closed support, yielding that $\operatorname{supp}(X_t)$ is Lebesgue-null and that $\dim_H(\operatorname{supp}(X_t)) = 2$ a.s. on $\{X_t \ne 0\}$ for all $d \ge 2$.

## Sources

- I. Iscoe, "On the supports of measure-valued critical branching Brownian motion", *The Annals of Probability* 16 (1988), 200–221.
- D. A. Dawson and K. J. Hochberg, "The carrying dimension of a stochastic measure diffusion", *The Annals of Probability* 7 (1979), 693–703.
- E. A. Perkins, "A space-time property of a class of measure-valued branching diffusions", *Transactions of the American Mathematical Society* 305 (1988), 743–795, Theorem A.
- E. A. Perkins, "The Hausdorff measure of the closed support of super-Brownian motion", *Annales de l'Institut Henri Poincaré (B)* 25 (1989), 205–224, Theorems 1 and 2 and Corollary 1.3.
