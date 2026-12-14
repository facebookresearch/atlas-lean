# Detailed convex convergence of FedAvg under partial participation

Let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement in each round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size, with effective step size $\tilde\eta := K\eta_g\eta_l$. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$, and satisfying $(G,B)$-bounded gradient dissimilarity for $G \ge 0$, $B \ge 1$: either $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x\in\mathbb R^d$, or—when every $f_i$ is convex and $f$ attains its minimum at $x^\star$—its relaxed convex form $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + 2\beta B^2(f(x)-f(x^\star))$. Assume further that every $f_i$ is convex ($\mu = 0$), $x^\star \in \arg\min f$, and $D := \|x^0 - x^\star\|$. For nonnegative weights $w_1,\dots,w_{R+1}$ (not all zero), let $\bar x^R$ denote the randomized output that equals $x^{r-1}$ with probability $w_r / \sum_{\tau=1}^{R+1} w_\tau$ for $r \in \{1,\dots,R+1\}$. Set $V^2 := \sigma^2\bigl(1 + \frac{S}{\eta_g^2}\bigr) + K\bigl(1 - \frac{S}{N}\bigr)G^2$.

For every global step size $\eta_g \ge 1$ and number of rounds $R \ge 1$, there exist weights $\{w_r\}_{r=1}^{R+1}$ and a local step size $\eta_l \le \frac{1}{(1+B^2)8\beta K\eta_g}$ such that

$$
\mathbb E[f(\bar x^R)] - f(x^\star)
\le \mathcal O\!\left(
\frac{V D}{\sqrt{R K S}}
+ \frac{D^{4/3}(\beta G^2)^{1/3}}{(R+1)^{2/3}}
+ \frac{B^2\beta D^2}{R}
\right).
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Proof depends on

- [One-round progress of FedAvg under partial participation](fedavg-one-round-progress.md)
- [Bounded local-update drift of FedAvg](fedavg-bounded-local-drift.md)
- General convex step-size tuning lemma with uniform weights $w_r = 1$ (arXiv:1910.06378, Appendix A, Lemma 2, `lemma:general`).

## Expansion

- Replace $\mathcal O(\cdot)$ by explicit universal constants via Lemma 2 (`lemma:general`) after combining the one-round progress and bounded-drift inequalities at $\mu = 0$.

## Remarks

The source's claims beyond the statement above.

> $\mathbb E[f(\bar x^R)] - f(x^\star) \le \mathcal O\!\left(\frac{MD}{\sqrt{RKS}} + \frac{D^{4/3}(\beta G^2)^{1/3}}{(R+1)^{2/3}} + \frac{B^2\beta D^2)}{R}\right)\,.$

— arXiv:1910.06378, Appendix D.1, Theorem V (`thm:fedavg-full`, general convex case, printed display with stray closing parenthesis; $V$ replaces $M$ above)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143. Theorem IV.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D, Equation (`eqn:fedavg-output`), Appendix D.1, Theorem V (`thm:fedavg-full`, general convex case), and Appendix D.2, proof of Theorems IV and V.
