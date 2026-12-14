# Detailed non-convex convergence of FedAvg under partial participation

Let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement per round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$ bounded below by $f^\star := \inf_x f(x) > -\infty$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$, and satisfying $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x \in \mathbb R^d$ with $G \ge 0$, $B \ge 1$. Set $F := f(x^0) - f^\star$. For nonnegative weights $w_1,\dots,w_{R+1}$ (not all zero), let $\bar x^R$ denote the randomized output that equals $x^{r-1}$ with probability $w_r / \sum_{\tau=1}^{R+1} w_\tau$ for $r \in \{1,\dots,R+1\}$. Set $V^2 := \sigma^2\bigl(1 + \frac{S}{\eta_g^2}\bigr) + K\bigl(1 - \frac{S}{N}\bigr)G^2$.

For every global step size $\eta_g \ge 1$ and number of rounds $R \ge 1$, there exist weights $\{w_r\}_{r=1}^{R+1}$ and a local step size $\eta_l \le \frac{1}{(1+B^2)8\beta K\eta_g}$ such that

$$
\mathbb E\bigl[\|\nabla f(\bar x^R)\|^2\bigr]
\le \mathcal O\!\left(
\frac{\beta V\sqrt{F}}{\sqrt{R K S}}
+ \frac{F^{2/3}(\beta G^2)^{1/3}}{(R+1)^{2/3}}
+ \frac{B^2\beta F}{R}
\right).
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Proof depends on

- Non-convex one-round descent and local-drift analysis for FedAvg under partial participation (derived by the smooth non-convex techniques of Karimireddy et al., arXiv:1910.06378).

## Expansion

- Supply explicit non-convex one-round progress and bounded-drift lemmas (since Appendix D.2 proves only the convex cases explicitly), record the boundedness-below convention $f^\star := \inf_x f(x) > -\infty$, and replace $\mathcal O(\cdot)$ by explicit constants.

## Remarks

The source's claims beyond the statement above.

> We will only prove the rate of convergence for convex functions here. The corresponding rates for non-convex functions are easy to derive following the techniques in the rest of the paper.

— arXiv:1910.06378, Appendix D.2, opening remark of Proof of convergence

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143. Theorem IV.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D, Equation (`eqn:fedavg-output`), Appendix D.1, Theorem V (`thm:fedavg-full`, non-convex case), and Appendix D.2 opening remark.
