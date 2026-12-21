# Detailed strongly convex convergence of FedAvg under partial participation

Under the [heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md) and the [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md), let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement in each round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size, with effective step size $\tilde\eta := K\eta_g\eta_l$. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$, and satisfying $(G,B)$-bounded gradient dissimilarity for $G \ge 0$, $B \ge 1$: either $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x\in\mathbb R^d$, or—when every $f_i$ is convex and $f$ attains its minimum at $x^\star$—its relaxed convex form $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + 2\beta B^2(f(x)-f(x^\star))$. Assume further that every $f_i$ is $\mu$-strongly convex with $\mu > 0$, $x^\star \in \arg\min f$, and $D := \|x^0 - x^\star\|$. For nonnegative weights $w_1,\dots,w_{R+1}$ (not all zero), let $\bar x^R$ denote the randomized output that equals $x^{r-1}$ with probability $w_r / \sum_{\tau=1}^{R+1} w_\tau$ for $r \in \{1,\dots,R+1\}$. Set $V^2 := \sigma^2\bigl(1 + \frac{S}{\eta_g^2}\bigr) + K\bigl(1 - \frac{S}{N}\bigr)G^2$.

For every global step size $\eta_g \ge 1$ and number of rounds $R \ge \frac{8(1+B^2)\beta}{\mu}$, there exist weights $\{w_r\}_{r=1}^{R+1}$ and a local step size $\eta_l \le \frac{1}{8(1+B^2)\beta K\eta_g}$ such that

$$
\mathbb E[f(\bar x^R)] - f(x^\star)
\le \tilde{\mathcal O}\!\left(
\frac{V^2}{\mu R K S}
+ \frac{\beta G^2}{\mu^2 R^2}
+ \mu D^2 \exp\!\left(-\frac{\mu}{16(1+B^2)\beta} R\right)
\right).
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Proof depends on

- [One-round progress of FedAvg under partial participation](fedavg-one-round-progress.md)
- [Bounded local-update drift of FedAvg](fedavg-bounded-local-drift.md)

## Expansion

- Prove that for every non-negative sequence $\{d_{r-1}\}_{r \ge 1}$ and parameters $\mu > 0$, $\eta_{\max} \in (0, 1/\mu]$, $c \ge 0$, and $R \ge \frac{1}{2\eta_{\max}\mu}$, there exists a constant step-size $\eta \le \eta_{\max}$ such that with weights $w_r := (1 - \mu\eta)^{1-r}$ and $W_R := \sum_{r=1}^{R+1} w_r$, $\frac{1}{W_R}\sum_{r=1}^{R+1} \bigl(\frac{w_r}{\eta}(1 - \mu\eta)d_{r-1} - \frac{w_r}{\eta}d_r + c\eta w_r\bigr) = \tilde{\mathcal{O}}\bigl(\mu d_0 \exp(-\mu\eta_{\max}R) + \frac{c}{\mu R}\bigr)$ (Karimireddy et al., 2020, Appendix B.2, Lemma 1).
- Prove that for constants $B, C, D > 0$, $\mu > 0$, and $\hat{\eta} > 0$, evaluating $D e^{-\mu \tilde{\eta} R / 2} / (\tilde{\eta} R) + B \tilde{\eta} + C \tilde{\eta}^2$ at $\tilde{\eta} = \min\{\hat{\eta},\, \frac{2\log(\max(2, \mu^2 R D / B))}{\mu R}\}$ yields an upper bound of $D e^{-\mu \hat{\eta} R / 2} / (\hat{\eta} R) + \frac{4 B \log(\max(2, \mu^2 R D / B))}{\mu R} + \frac{4 C \log^2(\max(2, \mu^2 R D / B))}{\mu^2 R^2}$ (not covered in Karimireddy et al. 2020, arXiv:1910.06378, Appendix D.3, proof of Theorem V).

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143. Theorem IV.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D.2, Theorem V (strongly convex case), and Appendix D.3, proof of Theorems I and V.
