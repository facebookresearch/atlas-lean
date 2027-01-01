# Descent with separate cohort and local stochastic errors

Let $d,N,K$ be positive integers and $1\le S\le N$ an integer. Use the Euclidean norm on $\mathbb R^d$. Let $f=N^{-1}\sum_{i=1}^N f_i$, where each $f_i:\mathbb R^d\to\mathbb R$ is differentiable with $\beta$-Lipschitz gradient for a common $\beta>0$. Neither convexity nor a lower bound on $f$ is assumed. Suppose $G\ge 0$ and $B\ge 1$ satisfy

$$
\frac1N\sum_{i=1}^N\|\nabla f_i(z)\|^2\le G^2+B^2\|\nabla f(z)\|^2
\qquad(z\in\mathbb R^d).
$$

Each stochastic gradient call at client $i$ uses a fresh draw from its distribution, independently of the other draws and cohort sampling. At every query $z$, the gradient estimate $g_i(z)$ has mean $\nabla f_i(z)$ and satisfies $\mathbb E\|g_i(z)-\nabla f_i(z)\|^2\le\sigma^2$ for a common $\sigma\ge 0$.

Run FedAvg from a deterministic $x^0$ with constant local step size $\eta_l>0$ and global step size $\eta_g\ge 1$. In each round $r\ge 1$, conditional on the preceding rounds, draw a cohort $\mathcal S_r$ uniformly without replacement from the $N$ clients, with $|\mathcal S_r|=S$. Starting at $x=x^{r-1}$, each selected client takes $K$ steps $y\mapsto y-\eta_l g_i(y)$ to obtain $y_{i,K}$. The server sets

$$
x^r=x+\frac{\eta_g}{S}\sum_{i\in\mathcal S_r}(y_{i,K}-x).
$$

Suppose $t=K\eta_g\eta_l\le[8(1+B^2)\beta]^{-1}$ and define $M\ge 0$ by

$$
M^2=\sigma^2\left(1+\frac{S}{\eta_g^2}\right)+K\left(1-\frac SN\right)G^2.
$$

Then for every round $r\ge 1$ all expectations below are finite and

$$
t\,\mathbb E\|\nabla f(x^{r-1})\|^2
\le 8\bigl(\mathbb E[f(x^{r-1})]-\mathbb E[f(x^r)]\bigr)
+\frac{32\beta M^2}{KS}t^2+144\beta^2G^2t^3.
$$

The expectations include the cohort and gradient draws over all rounds through $r$. The cohort term in $M^2$ vanishes when $S=N$, including $N=S=1$.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)

## Proof depends on

- [A uniform local-step drift bound for nonconvex FedAvg](a-uniform-local-step-drift-bound-for-nonconvex-fedavg.md)
- [Descent lemma](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/gradient-descent/gradient-descent-descent-lemma.md)
- [Mean of a vector sample without replacement](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/random-reshuffling/vector-sample-mean-without-replacement.md)
- [Mean-square error of a vector sample mean without replacement](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/random-reshuffling/vector-sample-mean-square-error-without-replacement.md)
- [Relaxed triangle inequality for the squared Euclidean norm](relaxed-triangle-inequality-squared-euclidean-norm.md)
- [Taking out what is known](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/cond-exp-mul-of-strongly-measurable-left.md)
- [Tower property of conditional expectation](../../../foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md)

## Sources

The recurrence in this form and its proof are derived here.

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020; open version arXiv:1910.06378, Appendix D.2, Theorem V, non-convex case, for the setting (not read; unverified).
