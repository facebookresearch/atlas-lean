# FedAvg descent recurrence for smooth non-convex objectives

Let $d,N,K$ be positive integers, $S\in\{1,\ldots,N\}$, and $f=N^{-1}\sum_{i=1}^N f_i$ for differentiable functions $f_i:\mathbb R^d\to\mathbb R$, not necessarily convex, with a common gradient Lipschitz constant $\beta>0$. Use the Euclidean norm. Suppose the client stochastic gradients are unbiased with variance at most $\sigma^2$ for $\sigma\ge0$ at every query, using fresh draws from the corresponding client's distribution independently of other draws and of cohort sampling. Suppose $G\ge0$ and $B\ge1$ satisfy the [bounded gradient dissimilarity](bounded-federated-gradient-dissimilarity.md)

$$
\frac1N\sum_{i=1}^N\|\nabla f_i(x)\|^2\le G^2+B^2\|\nabla f(x)\|^2\qquad(x\in\mathbb R^d).
$$

Run [FedAvg](fedavg-local-sgd-algorithm.md) from a deterministic $x^0$ with uniform size-$S$ cohorts drawn without replacement within each round, conditional on the preceding rounds, and with $K$ local steps per selected client. Let $\eta_g\ge1$ be the global step size, $\eta_l>0$ the constant local step size, and $t=K\eta_g\eta_l\le[8(1+B^2)\beta]^{-1}$. Let $M\ge0$ satisfy $M^2=\sigma^2(1+S/\eta_g^2)+K(1-S/N)G^2$. Then for every round $r\ge1$ the expectations below are finite and

$$
t\,\mathbb E\|\nabla f(x^{r-1})\|^2\le8\bigl(\mathbb E[f(x^{r-1})]-\mathbb E[f(x^r)]\bigr)+\frac{32\beta M^2}{KS}t^2+144\beta^2G^2t^3.
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)

## Proof depends on

- [Local-update drift of FedAvg](fedavg-local-update-drift.md)
- [Relaxed triangle inequality for the squared Euclidean norm](relaxed-triangle-inequality-squared-euclidean-norm.md)
- [Descent lemma for gradient descent](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md), for the smoothness inequality $f(y)\le f(x)+\langle\nabla f(x),y-x\rangle+\frac\beta2\|y-x\|^2$
- [Variance of the sample mean under simple random sampling](../../finite-population-survey-sampling/rand-exp-sq-sample-mean-sub-pop-mean.md), for the factor $(N-S)/(S(N-1))$ of sampling without replacement, the same factor as in the [convex distance recurrence](fedavg-convex-distance-recurrence.md), whose conclusion is a different, convex one

## Expansion

The proof given with this page has two steps, which a good expansion gives pages of their own: a bound on the drift of the local updates without convexity, and the descent inequality for $f$ over one round with the drift as an error term.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020; open version arXiv:1910.06378, Appendix D.2, Theorem V, non-convex case, for the setting.
- The recurrence in this form and its proof are derived here.
