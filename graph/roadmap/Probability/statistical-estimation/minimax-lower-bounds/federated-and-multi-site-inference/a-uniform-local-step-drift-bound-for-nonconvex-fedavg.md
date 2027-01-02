# A uniform local-step drift bound for nonconvex FedAvg

Let $d,N,K$ be positive integers and $1\le S\le N$ an integer. Use the Euclidean norm on $\mathbb R^d$. Let $f=N^{-1}\sum_{i=1}^N f_i$, where each $f_i:\mathbb R^d\to\mathbb R$ is differentiable with $\beta$-Lipschitz gradient for a common $\beta>0$. No convexity is assumed. Suppose $G\ge 0$ and $B\ge 1$ satisfy

$$
\frac1N\sum_{i=1}^N\|\nabla f_i(z)\|^2\le G^2+B^2\|\nabla f(z)\|^2
\qquad(z\in\mathbb R^d).
$$

Run FedAvg from a deterministic $x^0$ with constant step sizes $\eta_g\ge 1$ and $\eta_l>0$ such that

$$
t=K\eta_g\eta_l\le \frac{1}{8(1+B^2)\beta}.
$$

In each round the cohort is uniform among the size-$S$ subsets of the $N$ clients, conditional on the past. Each call to client $i$ uses a fresh draw from its distribution, independently of the other draws and cohort sampling. At every query $z$, the stochastic gradient $g_i(z)$ has mean $\nabla f_i(z)$ and satisfies $\mathbb E\|g_i(z)-\nabla f_i(z)\|^2\le\sigma^2$ for a common $\sigma\ge 0$.

Fix a round $r\ge 1$. Write $x=x^{r-1}$ and let $\mathbb E_{r-1}$ denote expectation conditional on the history before that round. Define virtual paths for every client, independently of the current cohort given this history, by

$$
y_{i,0}=x,\qquad y_{i,k+1}=y_{i,k}-\eta_l g_i(y_{i,k})\qquad(0\le k\le K-1).
$$

Only the selected clients contribute to the server update. Put $H=G^2+B^2\|\nabla f(x)\|^2$. Then almost surely

$$
D:=\max_{0\le k\le K}\frac1N\sum_{i=1}^N\mathbb E_{r-1}\|y_{i,k}-x\|^2
\le \left(\frac{t}{\eta_g}\right)^2\left(5H+\frac{3\sigma^2}{K}\right).
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)
- [Local-update drift of FedAvg](fedavg-local-update-drift.md): the virtual client paths, not the average over steps.
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Taking out what is known](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Tower property of conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)
- [Relaxed triangle inequality for the squared Euclidean norm](relaxed-triangle-inequality-squared-euclidean-norm.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

The uniform drift bound is derived here.

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020; open version arXiv:1910.06378, Appendix D.2, Theorem V, non-convex case, for the setting (not read; unverified).
