# Detailed convex convergence of FedAvg under partial participation

Let $d,N,K,R$ be positive integers and $S\in\{1,\ldots,N\}$. For each client $i\in\{1,\ldots,N\}$, let $f_i:\mathbb R^d\to\mathbb R$ be differentiable and convex, with $\beta$-Lipschitz gradient for a common $\beta>0$. Write $f=N^{-1}\sum_{i=1}^N f_i$, assume $f$ attains its minimum at $x^\star$, and let $D=\|x^0-x^\star\|$ for a fixed initial server point $x^0$. All norms are Euclidean. At a query $x$, client $i$ uses a stochastic gradient $g_i(x;\zeta)$ with mean $\nabla f_i(x)$ and $\mathbb E\|g_i(x;\zeta)-\nabla f_i(x)\|^2\le\sigma^2$, where $\sigma\ge0$. Each call draws a fresh sample from that client's distribution, independently of the other samples and the cohort draws.

Assume there are $G\ge0$ and $B\ge1$ such that, for every $x\in\mathbb R^d$,

$$
\frac1N\sum_{i=1}^N\|\nabla f_i(x)\|^2\le G^2+2\beta B^2\bigl(f(x)-f(x^\star)\bigr).
$$

The stronger bound with $B^2\|\nabla f(x)\|^2$ in place of $2\beta B^2(f(x)-f(x^\star))$ also suffices, by smoothness of $f$.

In each round $r\in\{1,\ldots,R\}$, FedAvg draws a uniform size-$S$ subset $\mathcal S_r$ of the clients conditional on the preceding rounds. Each selected client starts at $x^{r-1}$ and performs $K$ local stochastic-gradient steps with step size $\eta_l$; write $y^r_{i,K}$ for its final local point. The server sets $x^r=x^{r-1}+(\eta_g/S)\sum_{i\in\mathcal S_r}(y^r_{i,K}-x^{r-1})$, where $\eta_g$ is the global step size. For nonnegative weights $w_1,\ldots,w_{R+1}$ with positive sum, the output $\bar x^R$ is $x^{r-1}$ with conditional probability $w_r/\sum_{j=1}^{R+1}w_j$ given the server iterates. For $\eta_g\ge1$, define the nonnegative $M$ by

$$
M^2=\sigma^2\left(1+\frac{S}{\eta_g^2}\right)+K\left(1-\frac SN\right)G^2.
$$

There is an absolute constant $C>0$ such that, for every setup above and every $\eta_g\ge1$, there exist deterministic weights and a constant local step size $0<\eta_l\le[8(1+B^2)\beta K\eta_g]^{-1}$ for which

$$
\mathbb E[f(\bar x^R)]-f(x^\star)\le C\left(\frac{MD}{\sqrt{RKS}}+\frac{D^{4/3}(\beta G^2)^{1/3}}{(R+1)^{2/3}}+\frac{B^2\beta D^2}{R}\right).
$$

The expectation includes client sampling, stochastic gradients, and the output draw.

## Proof

If $D=0$, put all the output weight on $x^0$ and take any positive admissible step size. Otherwise set $T=R+1$, $\hat t=[8(1+B^2)\beta]^{-1}$, and use the effective step $t=K\eta_g\eta_l$. For fixed $0<t\le\hat t$, sum the [distance recurrence](fedavg-convex-distance-recurrence.md) with uniform weights. To include $x^R$ in the sum, use one auxiliary round from $x^R$ in the proof; that round is not needed to compute the output. The squared distances telescope, and the terminal squared distance is nonnegative. Thus the expected gap of the uniform output is at most

$$
\frac{3D^2}{tT}+\frac{12M^2}{KS}t+54\beta G^2t^2.
$$

Apply the [capped step-size balance](capped-step-size-balance.md) with $a=3D^2/T$, $b=12M^2/(KS)$, $c=54\beta G^2$, and cap $\hat t$. Its three terms give, respectively, the $B^2\beta D^2/R$, $MD/\sqrt{RKS}$, and $D^{4/3}(\beta G^2)^{1/3}/(R+1)^{2/3}$ contributions up to absolute constants, since $1+B^2\le2B^2$ and $T\ge R$. Take $\eta_l=t/(K\eta_g)$ for the step selected by that lemma.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)
- [Bounded gradient dissimilarity across clients](bounded-federated-gradient-dissimilarity.md)

## Proof depends on

- [FedAvg convex distance recurrence after absorbing drift](fedavg-convex-distance-recurrence.md)
- [Capped step-size balance for a three-term bound](capped-step-size-balance.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, [*SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*](https://arxiv.org/pdf/1910.06378), ICML 2020. Open version: Appendix D, equations (10)–(12), PDF p. 18; Appendix D.2, Theorem V, general convex case, p. 19; Appendix D.3, proof of Theorems I and V, pp. 21–22; Appendix B.2, Lemma 2, p. 15.
