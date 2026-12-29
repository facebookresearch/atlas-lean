# Bounded local-update drift of FedAvg

Let $N,d,K$ be positive integers. Use the equally weighted objective of the [multi-site model](federated-non-iid-multi-site-model.md) with the dissimilarity assumption below. For $1\le i\le N$, let $f_i:\mathbb R^d\to\mathbb R$ be the objective of client $i$. Each $f_i$ is differentiable with $\beta$-Lipschitz gradient and is $\mu$-strongly convex, where $\beta>0$ and $\mu\ge 0$ (ordinary convexity when $\mu=0$). Let $f=N^{-1}\sum_{i=1}^N f_i$ and $x^\star\in\arg\min f$.

For constants $G\ge 0$ and $B\ge 1$, assume either [bounded gradient dissimilarity](bounded-federated-gradient-dissimilarity.md) or its convex relaxation: one of the following bounds holds for all $z\in\mathbb R^d$, with Euclidean norms.

$$
\begin{aligned}
\frac1N\sum_{i=1}^N\|\nabla f_i(z)\|_2^2 &\le G^2+B^2\|\nabla f(z)\|_2^2,\\
\frac1N\sum_{i=1}^N\|\nabla f_i(z)\|_2^2 &\le G^2+2\beta B^2\bigl(f(z)-f(x^\star)\bigr).
\end{aligned}
$$

Run [FedAvg](fedavg-local-sgd-algorithm.md) from a fixed $x^0\in\mathbb R^d$ with $K$ local steps per round. Each round samples $S\in\{1,\ldots,N\}$ clients uniformly without replacement. Take the server and local step sizes $\eta_g,\eta_l$ and effective step size $\tilde\eta$ to satisfy

$$
\eta_g\ge 1,\qquad 0<\eta_l\le \frac{1}{8(1+B^2)\beta K\eta_g},\qquad
\tilde\eta=K\eta_g\eta_l.
$$

In round $r\ge 1$, let $\mathcal F_{r-1}$ denote the history before the round. Use the virtual trajectory of every client, independent of the cohort given $\mathcal F_{r-1}$: start at $y^r_{i,0}=x^{r-1}$ and set $y^r_{i,k}=y^r_{i,k-1}-\eta_l g^r_{i,k}$ for $1\le k\le K$. Only the sampled clients contribute to the server update.

At each step, condition on $\mathcal F_{r-1}$ and the preceding gradient draws $g^r_{i,1},\ldots,g^r_{i,k-1}$ on client $i$. The conditional mean of $g^r_{i,k}$ is $\nabla f_i(y^r_{i,k-1})$ and its conditional expected squared distance from that mean is at most $\sigma^2$, almost surely, for a common $\sigma\ge 0$.

The [local-update drift](fedavg-local-update-drift.md) averages the conditional mean squared displacements after each local step:

$$
\mathcal E_r=\frac{1}{KN}\sum_{i=1}^N\sum_{k=1}^K
\mathbb E\!\left[\|y^r_{i,k}-x^{r-1}\|_2^2\mid\mathcal F_{r-1}\right].
$$

In every round $r\ge 1$, taking expectation over the full run gives

$$
3\beta\tilde\eta\,\mathbb E[\mathcal E_r]
\le \frac{2\tilde\eta}{3}\bigl(\mathbb E[f(x^{r-1})]-f(x^\star)\bigr)
+\frac{\tilde\eta^2\sigma^2}{2K\eta_g^2}
+18\beta\tilde\eta^3G^2.
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Local-update drift of FedAvg](fedavg-local-update-drift.md)
- [Conditional expectation given a σ-field](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Second-moment recurrence for a FedAvg client](fedavg-client-drift-recurrence.md)
- [Closed form of a first-order affine recurrence](../../../../Algebra/algebraic-identities/first-order-affine-recurrences/eq-pow-mul-add-geom-sum.md)
- [Gradient norm bound for smooth lower-bounded functions](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-norm-gradient-sq-le.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020, PMLR 119, [supplement](https://proceedings.mlr.press/v119/karimireddy20a/karimireddy20a-supp.pdf), Appendix B.1 (A3)–(A5), Appendix D (10)–(11), D.1 (13)–(14), D.2 Theorem V and D.3 Lemmas 7–8.
- [arXiv:1910.06378v4](https://arxiv.org/abs/1910.06378v4), Appendix D.2–D.3, PDF pp. 19–21. The bound is Lemma 8 in the server-step range of Theorem V. The drift uses the indices in the definition in Lemma 7 and the conditioning convention in footnote 2.
