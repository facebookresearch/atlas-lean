# Detailed non-convex convergence of FedAvg under partial participation

Under the [heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md) and the [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md), let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement per round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$ bounded below by $f^\star := \inf_x f(x) > -\infty$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$ at every query, each call using a fresh draw independent of the other draws and of the cohort sampling, and satisfying $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x \in \mathbb R^d$ with $G \ge 0$, $B \ge 1$. The initial point $x^0$ is deterministic, and in each round the cohort is uniform among the subsets of size $S$, conditionally on the preceding rounds. Set $F := f(x^0) - f^\star$. For nonnegative weights $w_1,\dots,w_{R+1}$ (not all zero), let $\bar x^R$ denote the randomized output that equals $x^{r-1}$ with probability $w_r / \sum_{\tau=1}^{R+1} w_\tau$ for $r \in \{1,\dots,R+1\}$, the index being drawn independently of the run. Set $V^2 := \sigma^2\bigl(1 + \frac{S}{\eta_g^2}\bigr) + K\bigl(1 - \frac{S}{N}\bigr)G^2$.

There is an absolute constant $C>0$ such that, for every such setup, every global step size $\eta_g \ge 1$ and every number of rounds $R \ge 1$, there exist deterministic weights $\{w_r\}_{r=1}^{R+1}$ and a constant local step size $0<\eta_l \le \frac{1}{(1+B^2)8\beta K\eta_g}$ such that

$$
\mathbb E\bigl[\|\nabla f(\bar x^R)\|^2\bigr]
\le C\left(
\frac{V\sqrt{\beta F}}{\sqrt{R K S}}
+ \frac{(\beta F)^{2/3}G^{2/3}}{(R+1)^{2/3}}
+ \frac{B^2\beta F}{R}
\right).
$$

The expectation includes client sampling, stochastic gradients and the output draw. The three terms scale like $\|\nabla f\|^2$ when $f$ is multiplied by a constant, as the left side does.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)

## Proof depends on

- [Descent with separate cohort and local stochastic errors](descent-with-separate-cohort-and-local-stochastic-errors.md)
- [Capped step-size balance for a three-term bound](capped-step-size-balance.md)

## Expansion

The previous version of this page used the first two terms $\beta V\sqrt F/\sqrt{RKS}$ and $F^{2/3}(\beta G^2)^{1/3}/(R+1)^{2/3}$; compare that formula and the bound above with the cited theorem.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143. Theorem I.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D.2, Theorem V (non-convex case), and Appendix D.3 opening remark.
- The form of the bound given here and its proof are derived here.
