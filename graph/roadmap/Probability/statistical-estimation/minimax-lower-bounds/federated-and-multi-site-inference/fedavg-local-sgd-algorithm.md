# Federated Averaging (FedAvg / Local SGD) protocol

Federated Averaging (FedAvg) executes $K$ local stochastic gradient steps on each sampled site per communication round and aggregates the resulting parameter deltas on the server with global step size $\eta_g$ to reduce communication frequency.

Given a heterogeneous multi-site model with $M$ sites, initial parameter $w^{(0)} \in \mathbb{R}^d$, total communication rounds $R \ge 1$, local steps per round $K \ge 1$, cohort size $S \in \{1, \dots, M\}$, local step size $\eta_l > 0$, and server step size $\eta_g > 0$, **Generalized Federated Averaging (FedAvg / Local SGD)** generates iterates $(w^{(r)})_{r=0}^R$ as follows. At each round $r = 0, \dots, R - 1$:

1. **Cohort selection and broadcast:** the server samples a subset $\mathcal{S}_r \subseteq \{1, \dots, M\}$ of size $S$ (uniformly without replacement for equal weights $p_m = 1/M$) and broadcasts $w^{(r)}$ to every $m \in \mathcal{S}_r$.
2. **Local SGD updates:** each active site $m \in \mathcal{S}_r$ initializes $y_m^{(r, 0)} = w^{(r)}$ and performs $K$ local stochastic gradient steps

$$
y_m^{(r, k)} = y_m^{(r, k-1)} - \eta_l\, g_m\bigl(y_m^{(r, k-1)}; \xi_m^{(r, k-1)}\bigr), \qquad k = 1, \dots, K,
$$

then transmits the accumulated update $\Delta y_m^{(r)} = y_m^{(r, K)} - w^{(r)}$ to the server.
3. **Server aggregation:** the server updates the global iterate via

$$
w^{(r+1)} = w^{(r)} + \frac{\eta_g}{S} \sum_{m \in \mathcal{S}_r} \Delta y_m^{(r)}.
$$

Setting $\eta_g = 1$ (with equal site sample sizes) recovers the classical McMahan et al. FedAvg update $w^{(r+1)} = \frac{1}{S} \sum_{m \in \mathcal{S}_r} y_m^{(r, K)}$; setting $K = 1$ recovers synchronous distributed mini-batch SGD.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)

## Proof depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)

## Sources

- H. B. McMahan, E. Moore, D. Ramage, S. Hampson, and B. Agüera y Arcas, *Communication-efficient learning of deep networks from decentralized data*, Proceedings of the 20th International Conference on Artificial Intelligence and Statistics (AISTATS 2017), PMLR 54 (2017), 1273–1282, [PMLR](https://proceedings.mlr.press/v54/mcmahan17a.html), Algorithm 1.
- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic controlled averaging for federated learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119 (2020), 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html), Section 3 and Algorithm 1.
