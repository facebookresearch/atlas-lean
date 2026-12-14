# Convergence rate of FedAvg under partial participation and heterogeneity

For $L$-smooth, $\mu$-strongly convex heterogeneous site objectives under partial client participation ($S$ of $M$ sites), stochastic gradient variance $\sigma^2$, and $(G, B)$-gradient dissimilarity, FedAvg converges with additive variance, cohort-sampling, and client-drift error terms.

Let $F(w) = \frac{1}{M} \sum_{m=1}^M F_m(w)$ where every site objective $F_m : \mathbb{R}^d \to \mathbb{R}$ is $L$-smooth and $\mu$-strongly convex ($0 < \mu \le L$), stochastic gradients have variance at most $\sigma^2 \ge 0$, and the family satisfies $(G, B)$-bounded gradient dissimilarity ($\frac{1}{M} \sum_{m=1}^M \|\nabla F_m(w)\|_2^2 \le G^2 + B^2 \|\nabla F(w)\|_2^2$ with $B \ge 1$). Let $w^* = \arg\min_{w \in \mathbb{R}^d} F(w)$ with initial squared distance $D^2 = \|w^{(0)} - w^*\|_2^2$.

Suppose Generalized FedAvg runs for $R \ge 1$ rounds with $K \ge 1$ local steps, uniform without-replacement participation of $S \in \{1, \dots, M\}$ sites per round, server step size $\eta_g \ge \sqrt{S}$, and appropriately tuned local step size $\eta_l \le \frac{1}{8 (1 + B^2) L K \eta_g}$. Then to reach expected suboptimality $\mathbb{E}[F(\bar{w}^{(R)}) - F(w^*)] \le \epsilon$ ($\epsilon > 0$), the communication-round complexity of Theorem I of Karimireddy et al. (2020) is

$$
R = \tilde{O}\!\left(\frac{\sigma^2}{\mu K S \epsilon} + \frac{(1 - S/M)\, G^2}{\mu S \epsilon} + \frac{\sqrt{L}\, G}{\mu \sqrt{\epsilon}} + \frac{B^2 L}{\mu}\right),
$$

separating local stochastic variance, partial-participation client-sampling variance (vanishing at $S = M$), $K$-step client drift $\sqrt{L} G / (\mu \sqrt{\epsilon})$ (persisting at $S = M$ and $\sigma = 0$), and the condition-number term $B^2 L / \mu$. Analogous round complexities hold in Theorem I for general convex ($\mu = 0$) and smooth non-convex objectives.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Client drift lower bound for FedAvg under heterogeneity](fedavg-client-drift-lower-bound.md)

## Proof depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Detailed strongly convex convergence of FedAvg under partial participation](fedavg-strongly-convex-detailed-convergence.md)

## Expansion

Complete the source-stated output definition and the step-size and weighting choices in Appendix D.2, Theorem V. Resolve the open requirements of its strongly convex rate page and the intermediate one-round progress and bounded-drift pages. Record the source steps yielding the communication-round complexity, including the horizon restriction, the dependence hidden by $\widetilde{\mathcal O}$, and any externally cited proof result. The general convex and non-convex cases have their own expansion requirements on their respective pages.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic controlled averaging for federated learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119 (2020), 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html), Section 3.1, Theorem I.
- X. Li, K. Huang, W. Yang, S. Wang, and Z. Zhang, *On the convergence of FedAvg on non-IID data*, International Conference on Learning Representations (ICLR 2020), [OpenReview](https://openreview.net/forum?id=HJxNAnVtDS), Section 3, Theorem 1.
