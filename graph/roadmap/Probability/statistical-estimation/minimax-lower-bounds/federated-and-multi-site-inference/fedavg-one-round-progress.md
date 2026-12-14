# One-round progress of FedAvg under partial participation

Let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement in each round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size, with effective step size $\tilde\eta := K\eta_g\eta_l$. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$, and satisfying $(G,B)$-bounded gradient dissimilarity for $G \ge 0$, $B \ge 1$: either $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x\in\mathbb R^d$, or—when every $f_i$ is convex and $f$ attains its minimum at $x^\star$—its relaxed convex form $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + 2\beta B^2(f(x)-f(x^\star))$. Assume further that every $f_i$ is $\mu$-strongly convex ($\mu \ge 0$, with $\mu = 0$ being convexity) and $x^\star \in \arg\min f$.

If the local step size satisfies $\eta_l \le \frac{1}{(1+B^2)8\beta K\eta_g}$, then in every round $r \ge 1$ the iterates of [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md) satisfy

$$
\mathbb E\|x^r - x^\star\|^2
\le \Bigl(1 - \frac{\mu\tilde\eta}{2}\Bigr)\mathbb E\|x^{r-1} - x^\star\|^2
+ \frac{\tilde\eta^2\sigma^2}{KS}
+ \Bigl(1 - \frac{S}{N}\Bigr)\frac{4\tilde\eta^2 G^2}{S}
- \tilde\eta\bigl(\mathbb E[f(x^{r-1})] - f(x^\star)\bigr)
+ 3\beta\tilde\eta\,\mathbb E[\mathcal E_r],
$$

where $\mathcal E_r$ is the [local-update drift of FedAvg](fedavg-local-update-drift.md).

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Local-update drift of FedAvg](fedavg-local-update-drift.md)

## Proof depends on

- Unbiased stochastic-gradient variance bound and relaxed triangle inequality (arXiv:1910.06378, Appendix A, Lemma 4, `lem:independent`).
- Perturbed strong-convexity and smoothness inequality (arXiv:1910.06378, Appendix A, Lemma 5, `lem:magic`).
- Sampling-without-replacement variance factor $(1 - S/N)$ over uniform cohorts $\mathcal S^r$ of size $S$, and the tower property passing from $\mathbb E_{r-1}$ to $\mathbb E$.

## Expansion

- Formalize the cohort-sampling without-replacement variance identity, Lemma 5 (`lem:magic`), and the combination of the linear inner-product term and squared-gradient term in the conditional expansion under $8\beta\tilde\eta(B^2+1) \le 1$.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D.2, Lemma 7 (`lem:fedavg-progress`, one round progress).
