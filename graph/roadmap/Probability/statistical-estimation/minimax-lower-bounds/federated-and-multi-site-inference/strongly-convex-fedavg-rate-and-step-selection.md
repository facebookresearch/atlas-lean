# Detailed strongly convex convergence of FedAvg under partial participation

Under the [heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md) and the [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md), let $N \ge 1$ be the number of clients, $S \in \{1,\dots,N\}$ the cohort size sampled uniformly without replacement in each round, $K \ge 1$ the number of local SGD steps per round, $\eta_l > 0$ the local step size, and $\eta_g > 0$ the global step size, with effective step size $\tilde\eta := K\eta_g\eta_l$. Let $f_i:\mathbb R^d \to \mathbb R$ ($i\in\{1,\dots,N\}$) be $\beta$-smooth functions ($\beta > 0$) with $f := \frac{1}{N}\sum_{i=1}^N f_i$, admitting unbiased stochastic gradients $g_i$ of variance at most $\sigma^2 \ge 0$, and satisfying $(G,B)$-bounded gradient dissimilarity for $G \ge 0$, $B \ge 1$: either $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + B^2\|\nabla f(x)\|^2$ for all $x\in\mathbb R^d$, or—when every $f_i$ is convex and $f$ attains its minimum at $x^\star$—its relaxed convex form $\frac{1}{N}\sum_{i=1}^N \|\nabla f_i(x)\|^2 \le G^2 + 2\beta B^2(f(x)-f(x^\star))$. In each round the cohort is sampled uniformly conditional on the past, and the stochastic gradients use fresh oracle draws, independent across clients and steps and independent of the cohort and the past, with the stated conditional means and variance bounds. Assume further that every $f_i$ is $\mu$-strongly convex with $\mu > 0$, $x^\star \in \arg\min f$, and $D := \|x^0 - x^\star\|$. For nonnegative weights $w_1,\dots,w_{R+1}$ (not all zero), let $\bar x^R$ denote the randomized output that equals $x^{r-1}$ with probability $w_r / \sum_{\tau=1}^{R+1} w_\tau$ for $r \in \{1,\dots,R+1\}$. Set $V^2 := \sigma^2\bigl(1 + \frac{S}{\eta_g^2}\bigr) + K\bigl(1 - \frac{S}{N}\bigr)G^2$.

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
- [Fixed-step bound for a geometrically weighted recursion](fixed-step-geometric-recursion-bound.md): the contraction factor in the strongly convex case is $1-\mu\tilde\eta/2$.

## Proof depends on

- [One-round progress of FedAvg under partial participation](fedavg-one-round-progress.md)
- [Bounded local-update drift of FedAvg](fedavg-local-drift-bound.md)

## Expansion

- Complete the step selection in Appendix B.2, Lemma 1, for a nonnegative sequence, a step cap $0<\eta_{\max}\le 1/\mu$, $c\ge0$ and $R\ge 1/(2\mu\eta_{\max})$. Recover the upper rate $\tilde{\mathcal O}(\mu d_0\exp(-\mu\eta_{\max}R)+c/(\mu R))$. Check the geometric sum in the proof against the $R+1$ weights: its printed numerator uses the exponent $R$. Keep the weights defined and treat $c=0$ and $d_0=0$ without a logarithm of an undefined ratio.
- Track the constants when combining Lemmas 7 and 8 and averaging the recursion in Appendix D.3. Account for the last output $x^R$ in (12) without assuming an extra observed round. Specify the logarithmic factors suppressed in the bound.
- The following proposed tuning step still needs a proof. For positive $B,C,D,\mu,\hat\eta$ and a positive integer $R$, write $L=\log(\max(2,\mu^2 R D/B))$ and $h=\min(\hat\eta,2L/(\mu R))$. Here $B,C,D$ are scalar coefficients, not the client parameters above. Establish the proposed bound

    $$
    \frac{D e^{-\mu h R/2}}{h R}+Bh+Ch^2
    \le \frac{D e^{-\mu\hat\eta R/2}}{\hat\eta R}
       +\frac{4BL}{\mu R}+\frac{4CL^2}{\mu^2R^2},
    $$

    and justify how to apply it to the FedAvg recursion, including cases in which a noise or drift coefficient vanishes. The step choice printed in Appendix D.3 is different.

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich and A. T. Suresh, [*SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*](https://proceedings.mlr.press/v119/karimireddy20a.html), ICML 2020, PMLR 119, pp. 5132–5143. Sections 2–3.1, (A1) and Theorem I, give the assumptions and the round-complexity version.
- [Published supplement](https://proceedings.mlr.press/v119/karimireddy20a/karimireddy20a-supp.pdf#page=19), Appendix B.1, (A3)–(A5), PDF p. 14; Appendix D, Algorithm 2 and (10)–(14), p. 18; Appendix D.2, Theorem V, strongly convex case, p. 19, for the detailed rate, with $V^2$ here denoting the paper's $M^2$. Appendix B.2, proof of Lemma 1, pp. 14–15, and Appendix D.3, Lemmas 7 and 8 and proof of Theorems I and V, pp. 19–22, for the recursion and choice of weights.
- The same authors, [arXiv:1910.06378v4](https://arxiv.org/abs/1910.06378v4), Appendix D.2, Theorem V, and Appendix D.3, proof of Theorems I and V, for comparison. The detailed statement above follows the published supplement.
