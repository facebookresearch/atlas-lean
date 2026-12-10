# Convex Gaussian Min-Max Theorem (CGMT)

Under compactness and continuity, Gordon's inequality bounds the lower tail of $\Phi(G)$ by twice that of $\phi(g, h)$; when $S_w, S_u$ are convex and $\psi$ is convex–concave, Sion's minimax theorem gives the matching upper-tail bound, transferring sharp concentration from AO to PO.

Let $m, n \ge 1$, let $S_w \subset \mathbb{R}^n$ and $S_u \subset \mathbb{R}^m$ be nonempty compact sets, let $\psi : S_w \times S_u \to \mathbb{R}$ be continuous, and let $\Phi(G)$ and $\phi(g, h)$ be the Primary Optimization and Auxiliary Optimization values.

**Theorem (Convex Gaussian Min-Max Theorem; Thrampoulidis–Oymak–Hassibi, 2015, Theorem 3; Thrampoulidis–Abbasi–Hassibi, 2018, §II, Theorem 1).**

1. (General lower-tail inequality, no convexity required.) For every $c \in \mathbb{R}$,

$$
\mathbb{P}\bigl(\Phi(G) < c\bigr) \le 2\, \mathbb{P}\bigl(\phi(g, h) \le c\bigr).
$$

2. (Convex–concave upper-tail inequality.) Assume in addition that $S_w$ and $S_u$ are convex and $\psi(w, u)$ is convex in $w$ for each $u \in S_u$ and concave in $u$ for each $w \in S_w$. Then for every $c \in \mathbb{R}$,

$$
\mathbb{P}\bigl(\Phi(G) > c\bigr) \le 2\, \mathbb{P}\bigl(\phi(g, h) \ge c\bigr).
$$

3. (Concentration transfer to the PO and its minimizer.) Under the convexity assumptions of part 2, for every $\mu \in \mathbb{R}$ and $\varepsilon > 0$, $\mathbb{P}(|\Phi(G) - \mu| > \varepsilon) \le 2\, \mathbb{P}(|\phi(g, h) - \mu| \ge \varepsilon)$ (so $\mathbb{P}(|\phi(g, h) - \mu| \ge \varepsilon) \le p_\varepsilon$ implies $\mathbb{P}(|\Phi(G) - \mu| > \varepsilon) \le 2 p_\varepsilon$). Furthermore, if $\mathcal{S} \subset S_w$ is an open set (so $S_w \setminus \mathcal{S}$ is compact) such that the restricted AO value $\phi_{\mathcal{S}^c}(g, h) := \min_{w \in S_w \setminus \mathcal{S}} \max_{u \in S_u} (\|w\|_2 g^\top u + \|u\|_2 h^\top w + \psi(w, u))$ satisfies $\phi_{\mathcal{S}^c}(g, h) \ge \mu + 3\eta$ with probability at least $1 - p_1$ and $\phi(g, h) \le \mu + \eta$ with probability at least $1 - p_2$ for some $\eta > 0$, then every minimizer $w_\Phi(G)$ of the PO lies in $\mathcal{S}$ with probability at least $1 - 2(p_1 + p_2)$.

## Depends on

- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): Primary Optimization $\Phi(G)$, Auxiliary Optimization $\phi(g, h)$, and covariance comparison identity
- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md): Gordon's tail min-max comparison inequality

## Proof depends on

- [Primary and auxiliary Gaussian bilinear min-max problems](gaussian-bilinear-primary-and-auxiliary-optimization.md): exact covariance inequality between $X(w, u) = u^\top G w + \gamma\|w\|\|u\|$ and $Y(w, u)$
- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md): tail comparison yielding $\frac{1}{2}\mathbb{P}(\Phi(G) < c) \le \mathbb{P}(\phi(g, h) \le c)$

## Sources

- C. Thrampoulidis, S. Oymak, and B. Hassibi, "Regularized Linear Regression: A Precise Analysis of the Estimation Error", *Proceedings of Machine Learning Research (COLT)* 40 (2015), 1683–1709, Theorem 3, [PMLR v40](https://proceedings.mlr.press/v40/Thrampoulidis15.html).
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, §II (CGMT Theorem), [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720).
