# Second-moment recurrence for a FedAvg client

Consider the local steps of a client $i$ in one [FedAvg](fedavg-local-sgd-algorithm.md) round. Let $d\ge 1$ and $K\ge 2$ be integers. Suppose $f_i:\mathbb R^d\to\mathbb R$ is convex and differentiable with $\beta$-Lipschitz gradient, where $\beta>0$. For $B\ge 1$, take a local step size

$$
0<\eta_l\le \frac{1}{8(1+B^2)\beta K}.
$$

Let $\mathcal H_0$ be the history before the round and $x\in\mathbb R^d$ the square-integrable shared iterate known at that time. Write $y_0=x$ and $y_k=y_{k-1}-\eta_l g_k$ for $1\le k\le K$, where $g_k$ is the stochastic gradient at $y_{k-1}$. Set $\mathcal H_k=\sigma(\mathcal H_0,g_1,\ldots,g_k)$. For some $\sigma\ge 0$, suppose the noise $\xi_k=g_k-\nabla f_i(y_{k-1})$ satisfies, almost surely,

$$
\mathbb E[\xi_k\mid\mathcal H_{k-1}]=0,\qquad
\mathbb E[\|\xi_k\|_2^2\mid\mathcal H_{k-1}]\le\sigma^2
\qquad(1\le k\le K).
$$

For $0\le k\le K$ let $D_k=\mathbb E[\|y_k-x\|_2^2\mid\mathcal H_0]$ be the conditional mean squared displacement in the Euclidean norm. Then almost surely, for every $1\le k\le K$,

$$
D_k\le \left(1+\frac{2}{K-1}\right)D_{k-1}
    +2K\eta_l^2\|\nabla f_i(x)\|_2^2+\eta_l^2\sigma^2.
$$

## Depends on

- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Relaxed triangle inequality for the squared Euclidean norm](relaxed-triangle-inequality-squared-euclidean-norm.md)
- [The gradient update of a convex smooth function is non-expansive](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/norm-gradient-step-sub-le.md)
- [Tower property of conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020, PMLR 119, [supplement](https://proceedings.mlr.press/v119/karimireddy20a/karimireddy20a-supp.pdf), Appendix B.1 (A3)–(A5), Appendix D (10) and Appendix D.3, Lemma 8, first display of the proof.
- [arXiv:1910.06378v4](https://arxiv.org/abs/1910.06378v4), Appendix D.3, PDF p. 21, last inequality of the first display in the proof of Lemma 8, in local-step units (unit server step, $\tilde\eta=K\eta_l$). The coefficient of $D_{k-1}$ follows v4, not the minus sign in the proceedings supplement.
