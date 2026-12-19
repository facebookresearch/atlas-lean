# Conditional mean of FedAvg virtual local displacements

**Lemma (conditional form of the averaging step in Karimireddy et al., Appendix D.3, proof of Lemma 7).** Fix a FedAvg round $r\ge 1$ with $N\ge 1$ clients, cohort size $1\le S\le N$, and $K\ge 1$ local steps. Let $\mathcal F_{r-1}$ be the sigma-algebra of the history before the round, and let the starting server model $x=x^{r-1}\in\mathbb R^d$ be $\mathcal F_{r-1}$-measurable. Conditional on $\mathcal F_{r-1}$, assume that the cohort $\mathcal S^r\subseteq\{1,\ldots,N\}$ is sampled uniformly without replacement with size $S$, independently of the joint family of local stochastic-gradient draws $\{\zeta_{i,j}^r:1\le i\le N,\ 1\le j\le K\}$. This conditional independence is a hypothesis, not a consequence of uniform sampling.

Let $\eta_l>0$ be the local step size, and write $g_i(u;\zeta)\in\mathbb R^d$ for client $i$'s stochastic gradient, a measurable function of the evaluation point $u\in\mathbb R^d$ and the draw $\zeta$. For every $i\in\{1,\ldots,N\}$, whether sampled or not, define the virtual iterates by $y_{i,0}^r=x$ and

$$
y_{i,j}^r=y_{i,j-1}^r-\eta_l g_i(y_{i,j-1}^r;\zeta_{i,j}^r),\qquad 1\le j\le K.
$$

Let $\mathcal V_r=\sigma(\mathcal F_{r-1},\{y_{i,j}^r:1\le i\le N,\ 0\le j\le K\})$. Assume $\mathbb E[\|y_{i,k}^r-x\|]<\infty$ for all $1\le i\le N$ and $0\le k\le K$, where $\|\cdot\|$ is the Euclidean norm. Then for every $0\le k\le K$,

$$
\mathbb E\!\left[\frac{1}{S}\sum_{i\in\mathcal S^r}(y_{i,k}^r-x)\,\middle|\,\mathcal V_r\right]
=\frac{1}{N}\sum_{i=1}^N(y_{i,k}^r-x).
$$

## Proof

The recursion makes each virtual path a measurable function of $x$ and the local draws, so the paths are independent of the cohort conditional on $\mathcal F_{r-1}$. The cohort thus remains uniform conditional on $\mathcal V_r$, and each client has conditional inclusion probability $S/N$. Write the cohort sum as a sum over all clients with inclusion indicators. Each displacement is $\mathcal V_r$-measurable and integrable, so taking conditional expectation replaces each indicator by $S/N$ and gives the identity.

## Depends on

- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, ICML 2020, PMLR 119, 5132–5143. [Open version, arXiv:1910.06378v4](https://arxiv.org/abs/1910.06378v4), §3 (uniform client sampling), Appendix D, equations (10)–(11), and Appendix D.3, the opening expectation display in the proof of Lemma 7.
