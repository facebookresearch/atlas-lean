# Primary and auxiliary Gaussian bilinear min-max problems

The Convex Gaussian Min-Max Theorem compares a bilinear Gaussian matrix saddle-point problem (Primary Optimization $\Phi(G)$) with a vector-coupled Auxiliary Optimization $\phi(g, h)$ whose dimensionality collapses to scalar radial variables.

Let $m, n \ge 1$ be integers, let $S_w \subset \mathbb{R}^n$ and $S_u \subset \mathbb{R}^m$ be nonempty compact sets, and let $\psi : S_w \times S_u \to \mathbb{R}$ be a continuous deterministic function. Let $G \in \mathbb{R}^{m \times n}$ have i.i.d. $\mathcal{N}(0, 1)$ entries, and let $g \sim \mathcal{N}(0, I_m)$ and $h \sim \mathcal{N}(0, I_n)$ be independent standard Gaussian vectors.

**Definition (Primary and Auxiliary Optimizations; Thrampoulidis–Oymak–Hassibi, 2015).**

1. The *Primary Optimization (PO)* problem and its random optimal value $\Phi(G)$ are

$$
\Phi(G) := \min_{w \in S_w} \max_{u \in S_u}\; \Bigl(u^\top G w + \psi(w, u)\Bigr).
$$

2. The *Auxiliary Optimization (AO)* problem and its random optimal value $\phi(g, h)$ are

$$
\phi(g, h) := \min_{w \in S_w} \max_{u \in S_u}\; \Bigl(\|w\|_2\, g^\top u + \|u\|_2\, h^\top w + \psi(w, u)\Bigr).
$$

3. (Covariance comparison identity.) Introducing an independent standard Gaussian scalar $\gamma \sim \mathcal{N}(0, 1)$ and setting $X(w, u) := u^\top G w + \gamma \|w\|_2 \|u\|_2$ and $Y(w, u) := \|w\|_2 g^\top u + \|u\|_2 h^\top w$, both Gaussian fields have identical variances $\mathbb{E}[X(w, u)^2] = \mathbb{E}[Y(w, u)^2] = 2 \|w\|_2^2 \|u\|_2^2$, and for all $(w, u), (w', u') \in S_w \times S_u$,

$$
\mathbb{E}\bigl[X(w, u)\, X(w', u')\bigr] - \mathbb{E}\bigl[Y(w, u)\, Y(w', u')\bigr]
= \bigl(\|w\|_2 \|w'\|_2 - \langle w, w' \rangle\bigr)\bigl(\|u\|_2 \|u'\|_2 - \langle u, u' \rangle\bigr) \ge 0,
$$

with equality whenever $w = w'$ or $u = u'$.

## Depends on

None.

## Proof depends on

None.

## Background

- [Gordon's min-max Gaussian comparison inequality](gordon-min-max-gaussian-inequality.md): Gordon's min-max inequality driven by the exact covariance comparison identity

## Sources

- C. Thrampoulidis, S. Oymak, and B. Hassibi, "Regularized Linear Regression: A Precise Analysis of the Estimation Error", *Proceedings of Machine Learning Research (COLT)* 40 (2015), 1683–1709, §2–3, [PMLR v40](https://proceedings.mlr.press/v40/Thrampoulidis15.html).
- C. Thrampoulidis, E. Abbasi, and B. Hassibi, "Precise Error Analysis of Regularized $M$-Estimators in High Dimensions", *IEEE Transactions on Information Theory* 64 (2018), 5592–5628, §II, [doi:10.1109/TIT.2018.2840720](https://doi.org/10.1109/TIT.2018.2840720).
