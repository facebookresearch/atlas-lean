# The Tsaknakis–Spirakis descent for approximate Nash equilibria

Let $(R, C)$ be an $n \times n$ bimatrix game with payoffs in $[0, 1]$, with mixed profiles $(x, y) \in \Delta_n \times \Delta_n$, where $\Delta_n$ is the set of probability vectors in $\mathbb{R}^n$, and unit vectors $e_i$. At $(x, y)$, the regrets of the row and column players are

$$
\mathrm{reg}_r(x, y) = \max_{i} e_i^\top R y - x^\top R y, \qquad \mathrm{reg}_c(x, y) = \max_{j} x^\top C e_j - x^\top C y.
$$

The maximum regret is $g(x, y) = \max\{\mathrm{reg}_r(x, y), \mathrm{reg}_c(x, y)\}$, so that $(x, y)$ is an $\varepsilon$-[approximate Nash equilibrium](additive-approximate-nash-equilibrium.md) exactly when $g(x, y) \le \varepsilon$. This node covers the method of Tsaknakis and Spirakis: a descent on $g$ that, for every constant $\delta > 0$, reaches in time polynomial in $1/\delta$ and the size of the game a $\delta$-stationary profile $(x_s, y_s)$, one at which every directional derivative of $g$ is at least $-\delta$; the bounds on $g(x_s, y_s)$ given by the dual linear program of the descent step; and the strategy construction from $(x_s, y_s)$ and the dual strategies that yields a $(0.3393 + \delta)$-approximate Nash equilibrium in polynomial time.

## Expansion

Each step of the descent first equalizes the two regrets by a linear program that does not increase the maximum regret. Write $B_r(y)$ for the row player's pure best responses to $y$ and $B_c(x)$ for the column player's pure best responses to $x$. The step then minimizes $\gamma$ over $\gamma$ and profiles $(x', y')$ subject to

$$
\gamma \ge e_i^\top R y' - x^\top R y' - x'^\top R y + x^\top R y \quad (i \in B_r(y)), \qquad \gamma \ge x'^\top C e_j - x'^\top C y - x^\top C y' + x^\top C y \quad (j \in B_c(x)).
$$

When the optimum $\gamma$ satisfies $\gamma - g(x, y) \ge -\delta$, the profile is $\delta$-stationary; otherwise the profile moves to $(1 - \tfrac{\delta}{\delta + 2})(x, y) + \tfrac{\delta}{\delta + 2}(x', y')$.

The optimal solution of the dual program at $(x_s, y_s)$ gives a weight $P \in [0, 1]$, a dual strategy $w$ of the row player supported on $B_r(y_s)$ and a dual strategy $z$ of the column player supported on $B_c(x_s)$. For every profile $(x', y')$,

$$
g(x_s, y_s) \le P\bigl(w^\top R y' - x'^\top R y_s - x_s^\top R y' + x_s^\top R y_s\bigr) + (1 - P)\bigl(x'^\top C z - x'^\top C y_s - x_s^\top C y' + x_s^\top C y_s\bigr) + \delta .
$$

With $\lambda = w^\top R z - x_s^\top R z$ and $\mu = w^\top C z - w^\top C y_s$, this gives $g(x_s, y_s) \le \min\{P\lambda, (1 - P)\mu\} + \delta \le \lambda\mu/(\lambda + \mu) + \delta$ when $\lambda > 0$ and $\mu > 0$ (otherwise $(x_s, y_s)$ is already a $\delta$-approximate Nash equilibrium). The strategy construction returns $(x_s, y_s)$ when $\min\{\lambda, \mu\} \le \tfrac12$ or when $\tfrac12 < \min\{\lambda, \mu\}$ and $\max\{\lambda, \mu\} \le \tfrac23$, and $(w, z)$ when $\min\{\lambda, \mu\} \ge \tfrac23$; these cases give a $(\tfrac13 + \delta)$-approximate Nash equilibrium. In the remaining cases it returns the better of $(x_s, y_s)$ and a mixture of one player's dual and stationary strategies against the other's dual strategy, and these cases give the guarantee $0.3393 + \delta$. Chen, Deng, Huang, Li and Li show that this analysis is tight.

Pages needed: the regrets, the maximum regret and its directional derivatives; $\delta$-stationary profiles; the regret-equalization program; the descent program and its dual; the polynomial running time of the descent; the bound on $g(x_s, y_s)$ from the dual solution and its form in $\lambda$, $\mu$ and $P$; and the case analysis of the strategy construction with the $0.3393 + \delta$ bound.

## Depends on

- [Additive approximate Nash equilibrium](additive-approximate-nash-equilibrium.md)

## Proof depends on

None.

## Sources

- A. Deligkas, M. Fasoulakis and E. Markakis, *A polynomial-time algorithm for 1/3-approximate Nash equilibria in bimatrix games*, ACM Transactions on Algorithms 19(4) (2023), article 31; numbering and pages of arXiv:2204.11525v2: §2, pp. 3–4, for the regrets; §3, pp. 4–7, for the descent phase and its programs, Lemma 1, the dual program and the dual strategies, the parameters $\lambda$ and $\mu$, the strategy construction, Theorem 1, Lemmas 2 and 3 with their proofs, Corollary 1 and Lemma 4; footnote 1, p. 5, for $\delta$-stationary profiles; §1, p. 2, for the tightness of the analysis. <https://arxiv.org/abs/2204.11525v2>
- H. Tsaknakis and P. G. Spirakis, *An optimization approach for approximate Nash equilibria*, Internet Mathematics 5(4) (2008), 365–382, as presented by Deligkas, Fasoulakis and Markakis, §3 (not read; unverified). <https://doi.org/10.1080/15427951.2008.10129172>
- Z. Chen, X. Deng, W. Huang, H. Li and Y. Li, *On tightness of the Tsaknakis–Spirakis algorithm for approximate Nash equilibrium*, Proceedings of SAGT 2021, LNCS 12885, 97–111, as cited by Deligkas, Fasoulakis and Markakis, §1 (not read; unverified).
