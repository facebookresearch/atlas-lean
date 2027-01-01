# Local drift controls FedAvg gradient perturbations

**Lemma (Karimireddy et al., Appendix D.3, proof of Lemma 7, drift term in the estimate of $A_2$).** Consider a FedAvg round with $N\ge 1$ clients and $K\ge 1$ local steps. Let $\mathcal F$ be the sigma-algebra of the history before the round, let $x\in\mathbb R^d$ be the $\mathcal F$-measurable starting server model, and let $y_{i,k-1}\in\mathbb R^d$ be the point just before local step $k$ on client $i$'s virtual path, for $1\le i\le N$ and $1\le k\le K$, whether or not the client participates. Conditional on $\mathcal F$, assume $\mathcal S\subseteq\{1,\ldots,N\}$ is a uniform size-$S$ cohort sampled without replacement independently of the virtual paths, with $1\le S\le N$. Let $\|\cdot\|$ denote the Euclidean norm, and suppose each $f_i:\mathbb R^d\to\mathbb R$ is differentiable with $\|\nabla f_i(u)-\nabla f_i(v)\|\le\beta\|u-v\|$ for all $u,v\in\mathbb R^d$, where $\beta\ge 0$. Then

$$
\mathbb E\!\left[\left\|\frac{1}{KS}\sum_{i\in\mathcal S}\sum_{k=1}^K\bigl(\nabla f_i(y_{i,k-1})-\nabla f_i(x)\bigr)\right\|^2\,\middle|\,\mathcal F\right]
\le \frac{1}{KN}\sum_{i=1}^N\sum_{k=1}^K\mathbb E\!\left[\beta^2\|y_{i,k-1}-x\|^2\,\middle|\,\mathcal F\right].
$$

The conditional expectations are of nonnegative quantities and may take the value $+\infty$.

## Proof

For fixed paths and cohort, the squared norm of the average is at most the average of the squared norms. Gradient Lipschitz continuity then bounds each squared difference by $\beta^2\|y_{i,k-1}-x\|^2$. Conditional on the history and the paths, each client has inclusion probability $S/N$, so averaging over the cohort replaces the cohort mean by the all-client mean. Averaging over the paths conditional on $\mathcal F$ gives the stated bound.

## Depends on

- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020, PMLR 119, 5132–5143. [Open version, arXiv:1910.06378v4](https://arxiv.org/abs/1910.06378v4), Appendix D.3, proof of Lemma 7, the successive bounds on $A_2$ from the relaxed triangle inequality through the use of $\beta$-smoothness.
