# Heterogeneity-independent convergence of SCAFFOLD under partial participation

Without any bounded gradient-dissimilarity assumption on site heterogeneity, warm-started SCAFFOLD ($c_m^{(0)} = \nabla F_m(w^{(0)})$) eliminates client drift and reaches accuracy $\epsilon$ in $\tilde{O}(\sigma^2/(\mu K S \epsilon) + L/\mu + M/S)$ strongly convex rounds and $\tilde{O}(\sigma^2 D^2/(K S \epsilon^2) + L D^2/\epsilon + M F_0 / S)$ convex rounds.

Let $F(w) = \frac{1}{M} \sum_{m=1}^M F_m(w)$ where every site objective $F_m : \mathbb{R}^d \to \mathbb{R}$ is $L$-smooth (and convex in items 1–2 below) with unbiased stochastic gradients of variance at most $\sigma^2 \ge 0$ and **arbitrary** inter-site heterogeneity (no bound $G$ or $B$ is assumed on $\nabla F_m - \nabla F$). Let $w^* \in \arg\min_{w} F(w)$, $D^2 = \|w^{(0)} - w^*\|_2^2$, and $F_0 = F(w^{(0)}) - F(w^*)$. Assume control variates are initialized at $w^{(0)}$ via $c_m^{(0)} = \nabla F_m(w^{(0)})$ (the source notes that this initialization bounds the initial control-lag term in terms of $F_0$; Appendix E.1).

Running SCAFFOLD for $R \ge 1$ rounds with $K \ge 1$ local steps, uniform without-replacement participation of $S \in \{1, \dots, M\}$ sites per round, $\eta_g = \sqrt{S}$, and appropriately bounded local step size $\eta_l$ yields an averaged iterate $\bar{w}^{(R)}$ satisfying (Karimireddy et al. 2020, Theorem III):

1. **Strongly convex (every $F_m$ is $\mu$-strongly convex, $0 < \mu \le L$):** reaching $\mathbb{E}[F(\bar{w}^{(R)}) - F(w^*)] \le \epsilon$ requires

$$
R = \tilde{O}\!\left(\frac{\sigma^2}{\mu K S \epsilon} + \frac{L}{\mu} + \frac{M}{S}\right).
$$

2. **General convex ($\mu = 0$; following Theorem III as printed, with $M F_0 / S$ without a $1/\epsilon$ factor; Appendix E, Theorem VII's error bound gives $M F_0 / (S \epsilon)$):** reaching $\mathbb{E}[F(\bar{w}^{(R)}) - F(w^*)] \le \epsilon$ requires

$$
R = \tilde{O}\!\left(\frac{\sigma^2 D^2}{K S \epsilon^2} + \frac{L D^2}{\epsilon} + \frac{M F_0}{S}\right).
$$

3. **Smooth non-convex:** reaching $\mathbb{E}\|\nabla F(\bar{w}^{(R)})\|_2^2 \le \epsilon$ requires $R = O(\frac{L \sigma^2 F_0}{K S \epsilon^2} + (\frac{M}{S})^{2/3} \frac{L F_0}{\epsilon})$. All three round complexities are independent of inter-site heterogeneity $G$.

## Depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)
- [Client drift lower bound for FedAvg under heterogeneity](fedavg-client-drift-lower-bound.md)

## Proof depends on

- [SCAFFOLD control-variate federated optimization algorithm](scaffold-control-variate-algorithm.md)

## Expansion

A good expansion states the lemmas of the proof of Theorem III as Karimireddy et al. (2020) state them in Appendix E (from E.1, with the client drift (23) and the control lag (24)), with their locators: the bound on the control lag, the bound on the client drift, and the combined recursion that gives the strongly convex, general convex, and non-convex round complexities of Theorem III. It states no bound that the source does not state.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic controlled averaging for federated learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119 (2020), 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html), Section 5, Theorem III and Appendix E.
