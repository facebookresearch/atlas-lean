# Ruelle probability cascades

A Ruelle probability cascade of depth $r$ assigns random hierarchical probability weights $(v_\alpha)_{\alpha \in \mathbb{N}^r}$ to the leaves of an infinite $r$-level tree using independent Poisson–Dirichlet point processes, forming the canonical ultrametric reference system.

Let $r \ge 1$ be an integer, and fix strictly increasing cascade parameters

$$
0 = \zeta_0 < \zeta_1 < \zeta_2 < \dots < \zeta_r < \zeta_{r + 1} = 1,
$$

together with nondecreasing overlap levels $0 = q_0 \le q_1 \le \dots \le q_r \le q_{r + 1} = 1$. Let $\mathcal{A}_r := \mathbb{N}^r$ denote the leaves of the infinite rooted tree of depth $r$ with vertex set $\mathcal{T}_r = \{\emptyset\} \cup \bigcup_{p = 1}^{r} \mathbb{N}^p$. For two leaves $\alpha = (\alpha_1, \dots, \alpha_r)$ and $\beta = (\beta_1, \dots, \beta_r)$ in $\mathbb{N}^r$, let $\alpha \wedge \beta := \max\{p \in \{0, \dots, r\} : (\alpha_1, \dots, \alpha_p) = (\beta_1, \dots, \beta_p)\}$ denote the depth of their deepest common ancestor.

**Definition (Ruelle, 1987; Panchenko, 2013, §2.3).**

1. (Tree of Poisson point processes.) For each non-leaf vertex $u \in \mathbb{N}^{p - 1}$ ($1 \le p \le r$, with $\mathbb{N}^0 = \{\emptyset\}$), let $\Pi_u = \{u_{n} : n \in \mathbb{N}\}$ be an independent Poisson point process on $(0, \infty)$ with intensity measure $\zeta_p x^{-1 - \zeta_p}\, dx$, enumerated in decreasing order $u_1 > u_2 > \dots > 0$.

2. (Ruelle probability cascade weights.) For every leaf $\alpha = (\alpha_1, \dots, \alpha_r) \in \mathbb{N}^r$, define the unnormalized path product and normalized *Ruelle probability cascade (RPC)* weight by

$$
w_\alpha := \prod_{p = 1}^{r} u_{(\alpha_1, \dots, \alpha_{p - 1}),\, \alpha_p},
\qquad
v_\alpha := \frac{w_\alpha}{\sum_{\beta \in \mathbb{N}^r} w_\beta}.
$$

Because $0 < \zeta_1 < \dots < \zeta_r < 1$, the denominator $\sum_{\beta \in \mathbb{N}^r} w_\beta$ is almost surely finite and strictly positive, so $(v_\alpha)_{\alpha \in \mathbb{N}^r}$ is a random probability distribution on $\mathbb{N}^r$.

3. (Ultrametric overlap structure.) Drawing independent replicas $\alpha^1, \alpha^2, \dots$ from $(v_\alpha)$ produces the *ultrametric overlap array* $Q_{\ell, \ell'} := q_{\alpha^\ell \wedge \alpha^{\ell'}}$ (so the diagonal entries equal $Q_{\ell, \ell} = q_r$ since $\alpha^\ell \wedge \alpha^\ell = r$), whose marginal distribution is $\mathbb{P}(\alpha^1 \wedge \alpha^2 < p) = \zeta_p$ for $1 \le p \le r$, and which satisfies $Q_{1, 2} \ge \min(Q_{1, 3}, Q_{2, 3})$ deterministically.

## Depends on

None.

## Proof depends on

None.

## Background

- [The Parisi functional](../sherrington-kirkpatrick-model/parisi-functional.md): admissible Parisi parameters $0 = m_0 \le \dots \le m_k = 1$ governing the cascade levels

## Sources

- D. Ruelle, "A mathematical reformulation of Derrida's REM and GREM", *Communications in Mathematical Physics* 108 (1987), 225–239, §2, [doi:10.1007/BF01210613](https://doi.org/10.1007/BF01210613).
- D. Panchenko, *The Sherrington–Kirkpatrick Model*, Springer Monographs in Mathematics, Springer, 2013, Chapter 2, §2.3, [doi:10.1007/978-1-4614-6289-7](https://doi.org/10.1007/978-1-4614-6289-7).
