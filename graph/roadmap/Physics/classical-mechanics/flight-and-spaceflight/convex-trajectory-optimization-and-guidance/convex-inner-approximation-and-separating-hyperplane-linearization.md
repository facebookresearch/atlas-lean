# Conservative separating-hyperplane inner approximation of keep-out zones

Because the ellipsoidal keep-out function $g_{\mathrm{koz}}(r) = 1 - (r - r_0)^\top Q(r - r_0)$ ($Q \succ 0$) is concave, its first-order linearization at any reference point $\bar r$ defines a closed half-space wholly contained in the collision-free exterior $\{r : g_{\mathrm{koz}}(r) \le 0\}$.

Let $Q \in \mathbb{R}^{3 \times 3}$ be symmetric positive definite ($Q \succ 0$), $r_0 \in \mathbb{R}^3$ be the keep-out center, and $g_{\mathrm{koz}}(r) = 1 - (r - r_0)^\top Q (r - r_0)$. For any reference point $\bar r \in \mathbb{R}^3 \setminus \{r_0\}$, define the linearized half-space constraint

$$
\hat g_{\mathrm{koz}}(r; \bar r) = g_{\mathrm{koz}}(\bar r) + \nabla g_{\mathrm{koz}}(\bar r)^\top (r - \bar r) = 1 + (\bar r - r_0)^\top Q (\bar r - r_0) - 2(\bar r - r_0)^\top Q (r - r_0) \le 0.
$$

**Lemma (Conservative convex inner approximation).**
1. **Strict inner approximation.** For every $\bar r \in \mathbb{R}^3$ and every $r \in \mathbb{R}^3$,

$$
g_{\mathrm{koz}}(r) \le \hat g_{\mathrm{koz}}(r; \bar r),
$$

with strict inequality whenever $r \neq \bar r$. In particular, every point $r$ satisfying the affine constraint $\hat g_{\mathrm{koz}}(r; \bar r) \le 0$ automatically satisfies the exact nonconvex keep-out constraint $g_{\mathrm{koz}}(r) \le 0$.
2. **Feasibility preservation.** Whenever $\bar r$ is itself collision-free ($g_{\mathrm{koz}}(\bar r) \le 0$), the half-space $\{r : \hat g_{\mathrm{koz}}(r; \bar r) \le 0\}$ is nonempty and contains $\bar r$. Moreover, if $\bar r$ lies strictly outside the ellipsoid ($(\bar r - r_0)^\top Q (\bar r - r_0) > 1$), the tightened boundary hyperplane $(\bar r - r_0)^\top Q (r - r_0) = \sqrt{(\bar r - r_0)^\top Q (\bar r - r_0)}$ is tangent to the ellipsoid and strictly separates the entire ellipsoid from $\bar r$.

**Proof.** Expanding $g_{\mathrm{koz}}(r)$ around $\bar r$ using symmetry of $Q$ gives the exact quadratic identity

$$
g_{\mathrm{koz}}(r) = 1 - \bigl((\bar r - r_0) + (r - \bar r)\bigr)^\top Q \bigl((\bar r - r_0) + (r - \bar r)\bigr) = \hat g_{\mathrm{koz}}(r; \bar r) - (r - \bar r)^\top Q (r - \bar r).
$$

Because $Q \succ 0$, $(r - \bar r)^\top Q (r - \bar r) \ge 0$ with equality if and only if $r = \bar r$. Thus $g_{\mathrm{koz}}(r) \le \hat g_{\mathrm{koz}}(r; \bar r)$, so $\hat g_{\mathrm{koz}}(r; \bar r) \le 0 \implies g_{\mathrm{koz}}(r) \le 0$. Setting $r = \bar r$ gives $\hat g_{\mathrm{koz}}(\bar r; \bar r) = g_{\mathrm{koz}}(\bar r) \le 0$, proving $\bar r$ belongs to the half-space. For the tangent separating plane, Cauchy–Schwarz in the $Q$-inner product $\langle a, b\rangle_Q = a^\top Q b$ shows that every $r$ with $\|r - r_0\|_Q < 1$ satisfies $\langle \bar r - r_0, r - r_0\rangle_Q \le \|\bar r - r_0\|_Q \|r - r_0\|_Q < \|\bar r - r_0\|_Q$.

## Depends on

- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Keep-out zone, docking corridor, and attitude keep-out cone constraints](nonconvex-keep-out-zone-and-docking-corridor-constraints.md)

## Proof depends on

- [First-order condition for convexity](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)
- [Keep-out zone, docking corridor, and attitude keep-out cone constraints](nonconvex-keep-out-zone-and-docking-corridor-constraints.md)

## Sources

- D. Morgan, S.-J. Chung, and F. Y. Hadaegh, *Model predictive control of swarms of spacecraft using sequential convex programming*, Journal of Guidance, Control, and Dynamics 37(6) (2014), 1725–1740, [doi:10.2514/1.G000218](https://doi.org/10.2514/1.G000218), Section III, Lemma 1 (Convex inner approximation of keep-out zones).
- X. Liu and P. Lu, *Solving nonconvex optimal control problems by convex optimization*, Journal of Guidance, Control, and Dynamics 37(3) (2014), 750–765, [doi:10.2514/1.62110](https://doi.org/10.2514/1.62110), Section II (Concave inequality convexification).
