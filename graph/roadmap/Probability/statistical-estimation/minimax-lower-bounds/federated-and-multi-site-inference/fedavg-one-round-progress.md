# One-round progress of FedAvg under partial participation

Under the [heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md), let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size, with effective step size $\tilde\eta := K\eta_g\eta_l$. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$, admitting stochastic gradients $g_i$, and satisfying $(G,B)$-bounded gradient dissimilarity for $G \ge 0$, $B \ge 1$: either $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x\in\mathbb R^d$, or—when every $f_i$ is convex and $f$ attains its minimum at $x^\star$—its relaxed convex form $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + 2\beta B^2(f(x)-f(x^\star))$. Assume further that every $f_i$ is $\mu$-strongly convex ($\mu \ge 0$, with $\mu = 0$ being convexity) and $x^\star \in \arg\min f$. Each local step uses a fresh stochastic draw: conditional on the history before the step, the stochastic gradient at the current local iterate is unbiased and has variance at most $\sigma^2 \ge 0$. The noise of different clients is independent. Conditional on all previous rounds, the cohort of a round is uniform among the subsets of $S$ clients and independent of the full virtual draws of the round, that is, of the stochastic gradients that all $N$ clients would use in it.

If the local step size satisfies $\eta_l \le \frac{1}{(1+B^2)8\beta K\eta_g}$, then in every round $r \ge 1$ the iterates of the [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md) satisfy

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


- [Conditional mean of FedAvg virtual local displacements](fedavg-virtual-local-displacement-mean.md)
- [Local drift controls FedAvg gradient perturbations](fedavg-gradient-perturbation-from-local-drift.md)

## Expansion

The proof dependencies establish the conditional cohort-mean identity for virtual local displacements under independent cohort selection and bound the sampled true-gradient perturbation by the pre-step local drift. It remains to prove the exact finite-population variance bound for the client gradients at the server model, including zero sampling variance under full participation, and to justify the stochastic-gradient contribution for adaptive local iterates before assembling the one-round estimate.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D.3, Lemma 7 (one round progress).
