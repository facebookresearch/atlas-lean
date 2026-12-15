# Bounded local-update drift of FedAvg

Under the [heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md) and the [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md), let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement in each round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size, with effective step size $\tilde\eta := K\eta_g\eta_l$. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$, and satisfying $(G,B)$-bounded gradient dissimilarity for $G \ge 0$, $B \ge 1$: either $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x\in\mathbb R^d$, or—when every $f_i$ is convex and $f$ attains its minimum at $x^\star$—its relaxed convex form $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + 2\beta B^2(f(x)-f(x^\star))$. Assume further that every $f_i$ is $\mu$-strongly convex ($\mu \ge 0$) and $x^\star \in \arg\min f$.

If the local step size satisfies $\eta_l \le \frac{1}{(1+B^2)8\beta K\eta_g}$, then in every round $r \ge 1$ the [local-update drift of FedAvg](fedavg-local-update-drift.md) $\mathcal E_r$ satisfies

$$
3\beta\tilde\eta\,\mathbb E[\mathcal E_r]
\le \frac{2\tilde\eta}{3}\bigl(\mathbb E[f(x^{r-1})] - f(x^\star)\bigr)
+ \frac{\tilde\eta^2\sigma^2}{2K\eta_g^2}
+ 18\beta\tilde\eta^3 G^2.
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Local-update drift of FedAvg](fedavg-local-update-drift.md)

## Proof depends on

None.

## Expansion

- Prove the relaxed triangle inequality $\|u + v\|^2 \le (1 + \alpha)\|u\|^2 + (1 + \alpha^{-1})\|v\|^2$ for all $u, v \in \mathbb{R}^d$ and $\alpha > 0$ (Karimireddy et al. 2020, arXiv:1910.06378, Appendix D.2, proof of Lemma 8).
- Prove the one-step client-drift recursion $\frac{1}{N}\sum_{i=1}^N \mathbb{E}\|y_{i,k}^r - x^{r-1}\|^2 \le \bigl(1 + \frac{1}{K-1}\bigr)\frac{1}{N}\sum_{i=1}^N \mathbb{E}\|y_{i,k-1}^r - x^{r-1}\|^2 + 6 K \eta_l^2 (B^2 \beta \mathbb{E}[f(x^{r-1}) - f(x^\star)] + G^2) + \eta_l^2 \sigma^2$ under $\eta_l \le (8 \beta K B)^{-1}$ (Karimireddy et al. 2020, arXiv:1910.06378, Appendix D.2, proof of Lemma 8).

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D.2, Lemma 8.
