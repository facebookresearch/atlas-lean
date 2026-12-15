# Local-update drift of FedAvg

In round $r \ge 1$ of the [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md) under the [heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md) on $N \ge 1$ clients with $K \ge 1$ local steps, starting from the shared round-$(r-1)$ iterate $x^{r-1} \in \mathbb R^d$, let the virtual local iterates on every client $i \in \{1,\dots,N\}$ be defined by $y_{i,0}^r := x^{r-1}$ and

$$
y_{i,k}^r := y_{i,k-1}^r - \eta_l g_i(y_{i,k-1}^r) \qquad (k = 1,\dots,K),
$$

where the local stochastic updates are agnostic to the uniformly sampled cohort $\mathcal S^r \subseteq \{1,\dots,N\}$ of size $S$ (the server aggregates only $i \in \mathcal S^r$ via $x^r = x^{r-1} + \frac{\eta_g}{S}\sum_{i\in\mathcal S^r}(y_{i,K}^r - x^{r-1})$).

The **local-update drift** in round $r$ is

$$
\mathcal E_r := \frac{1}{KN}\sum_{k=1}^K\sum_{i=1}^N \mathbb E_{r-1}\bigl[\|y_{i,k}^r - x^{r-1}\|^2\bigr],
$$

where $\mathbb E_{r-1}[\cdot]$ denotes expectation conditioned on all randomness generated prior to round $r$.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Proof depends on

None.

## Expansion

- Prove that the virtual local iterates $y_{i,k}^r$ are independent of the sampled cohort $\mathcal{S}^r$ and satisfy the exact expectation identity $\mathbb{E}_{\mathcal{S}^r}[\frac{1}{S}\sum_{i \in \mathcal{S}^r} (y_{i,k}^r - x^{r-1})] = \frac{1}{N}\sum_{i=1}^N (y_{i,k}^r - x^{r-1})$ (Karimireddy et al. 2020, arXiv:1910.06378, Appendix D.2, proof of Lemma 7).

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic Controlled Averaging for Federated Learning*, Proceedings of the 37th International Conference on Machine Learning, PMLR 119 (2020), 5132–5143.
- Open version with appendices: arXiv:1910.06378, <https://arxiv.org/abs/1910.06378>. Appendix D and Appendix D.2, Lemma 7 and proof footnote.
