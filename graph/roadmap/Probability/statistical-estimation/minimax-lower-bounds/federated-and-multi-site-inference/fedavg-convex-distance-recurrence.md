# FedAvg convex distance recurrence after absorbing drift

Let $d,N,K$ be positive integers, $S\in\{1,\ldots,N\}$, and $f=N^{-1}\sum_{i=1}^N f_i$ for differentiable convex functions $f_i:\mathbb R^d\to\mathbb R$ with a common gradient Lipschitz constant $\beta>0$. Use the Euclidean norm. Fix a minimizer $x^\star$ of $f$ and a deterministic initial point $x^0$. Suppose the client stochastic gradients are unbiased with variance at most $\sigma^2$ for $\sigma\ge0$ at every query, using fresh draws from the corresponding client's distribution independently of other draws and of cohort sampling. Suppose $G\ge0$ and $B\ge1$ satisfy the convex dissimilarity bound

$$
\frac1N\sum_{i=1}^N\|\nabla f_i(x)\|^2\le G^2+2\beta B^2(f(x)-f(x^\star))\qquad(x\in\mathbb R^d).
$$

Run FedAvg with uniform size-$S$ cohorts drawn without replacement within each round, conditional on the preceding rounds, and with $K$ local steps per selected client. Let $\eta_g\ge1$ be the global step size, $\eta_l>0$ the constant local step size, and $t=K\eta_g\eta_l\le[8(1+B^2)\beta]^{-1}$. For each available server iterate $x^j$, put $d_j=\mathbb E\|x^j-x^\star\|^2$ and $h_j=\mathbb E[f(x^j)]-f(x^\star)$. Let $M\ge0$ satisfy $M^2=\sigma^2(1+S/\eta_g^2)+K(1-S/N)G^2$. For every round $r\ge1$ of the run,

$$
h_{r-1}\le\frac{3}{t}(d_{r-1}-d_r)+\frac{12M^2}{KS}t+54\beta G^2t^2.
$$

## Proof

Condition on the past before round $r$, write $\mathbb E_{r-1}$ for this conditional expectation, and set $x=x^{r-1}$ and $F=f(x)-f(x^\star)$. Write $y_{i,k}$ for the local point after $k$ steps from $y_{i,0}=x$, extending the local paths to unselected clients with auxiliary draws of the same law. Use the pre-update drift $P=(KN)^{-1}\sum_{i=1}^N\sum_{k=1}^K\mathbb E_{r-1}\|y_{i,k-1}-x\|^2$. Over the sampled clients and the $K$ steps, let $v$ be the average of the starting gradients $\nabla f_i(x)$, $a$ the average of the differences $\nabla f_i(y_{i,k-1})-\nabla f_i(x)$, and $e$ the average of the oracle errors at $y_{i,k-1}$. Then $x^r=x-t(v+a+e)$.

The inner-product estimate in the one-round progress proof gives $\mathbb E_{r-1}\langle v+a+e,x-x^\star\rangle\ge F-\beta P$. Smoothness and Jensen's inequality give $\mathbb E_{r-1}\|a\|^2\le\beta^2P$. Conditional on the cohort and the past, $v$ is fixed and the oracle errors have conditional mean zero in call order, so $\mathbb E_{r-1}\langle v,e\rangle=0$ and $\mathbb E_{r-1}\|e\|^2\le\sigma^2/(KS)$. Group $v+e$ before using the squared triangle bound with $a$; this does not require the oracle errors to be orthogonal to later local gradients.

With $q=1-S/N$, the without-replacement variance bound gives $2\mathbb E_{r-1}\|v\|^2\le8\beta(1+B^2)F+4qG^2/S$. Indeed, for $N>1$ the variance of $v$ is $(N-S)/(S(N-1))$ times the population mean squared deviation of the starting gradients; this factor is at most $2q/S$. For $N=1$ the variance is zero. Use dissimilarity to bound the population deviation and smoothness to bound $\|\nabla f(x)\|^2\le2\beta F$. Expanding the squared distance and using the cap on $t$ now gives

$$
\mathbb E_{r-1}\|x^r-x^\star\|^2\le\|x-x^\star\|^2-tF+3\beta tP+t^2\left(\frac{2\sigma^2}{KS}+\frac{4qG^2}{S}\right).
$$

The bounded-drift estimate gives $3\beta t\,\mathbb E P\le(2t/3)h_{r-1}+t^2\sigma^2/(2K\eta_g^2)+18\beta t^3G^2$. An estimate written for the mean of the post-update distances also bounds $P$: the post-update sum differs from the pre-update sum only by adding the terminal squared distances and removing the zero initial squared distances. In particular the pre-update drift is zero when $K=1$. Take expectations, substitute the drift bound, and move the remaining gap term to the left. After division by $t/3$, the coefficient of $t$ is at most $12M^2/(KS)$, and the coefficient of $t^2$ is $54\beta G^2$.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)

## Proof depends on

- [One-round progress of FedAvg under partial participation](fedavg-one-round-progress.md)
- [Bounded local-update drift of FedAvg](fedavg-local-drift-bound.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, [*SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*](https://arxiv.org/pdf/1910.06378), ICML 2020. Open version: Appendix D.3, Lemma 7 and its proof, PDF pp. 19–20; Lemma 8 and the combined recurrence in the proof of Theorems I and V, pp. 21–22. The recurrence above uses the case $\mu=0$ with loosened noise constants.
