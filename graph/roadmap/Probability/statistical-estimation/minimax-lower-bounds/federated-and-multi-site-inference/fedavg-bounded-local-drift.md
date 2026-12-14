# Bounded local-update drift of FedAvg

Let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement in each round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size, with effective step size $\tilde\eta := K\eta_g\eta_l$. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$, and satisfying $(G,B)$-bounded gradient dissimilarity for $G \ge 0$, $B \ge 1$: either $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x\in\mathbb R^d$, or—when every $f_i$ is convex and $f$ attains its minimum at $x^\star$—its relaxed convex form $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + 2\beta B^2(f(x)-f(x^\star))$. Assume further that every $f_i$ is $\mu$-strongly convex ($\mu \ge 0$) and $x^\star \in \arg\min f$.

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

- Base case $K = 1$ ($\mathcal E_r = 0$) and recursive local-step drift inequality for $K \ge 2$ via the relaxed triangle inequality with $a = \frac{1}{K-1}$ (arXiv:1910.06378, Appendix D.2, proof of Lemma 8, `lem:fedavg-error-bound`).
- Unrolling the geometric recursion and applying $(G,B)$-bounded gradient dissimilarity, followed by $8(B^2+1)\beta\tilde\eta \le 1$ (arXiv:1910.06378, Appendix D.2, final display of proof of Lemma 8, `lem:fedavg-error-bound`, and combination step in proof of Theorems IV and V).

## Expansion

- Formalize the $K=1$ base case and the $K \ge 2$ geometric unrolling bound $(1 + \frac{2}{K-1})^\tau$ in the proof of Lemma 8 (`lem:fedavg-error-bound`, arXiv:1910.06378, Appendix D.2), checking the numerical constants and the $\eta_g \ge 1$ condition used in the variance term.

## Remarks

The source's claims beyond the statement above.

> $3\beta\tilde\eta \mathcal E_r \le \frac{2\tilde\eta}{3}(\mathbb E[f(x^{r-1})] ) - f(x^\star) + \frac{\tilde\eta^2\sigma^2}{2K\eta_g^2} + 18\beta\tilde\eta^3 G^2\,.$

— arXiv:1910.06378, Appendix D.2, Lemma 8 (`lem:fedavg-error-bound`, printed display with misplaced closing parenthesis; the proof's grouped form is stated above)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D.2, Lemma 8 (`lem:fedavg-error-bound`, bounded drift), its final proof display, and the combination step in the proof of Theorems IV and V.
