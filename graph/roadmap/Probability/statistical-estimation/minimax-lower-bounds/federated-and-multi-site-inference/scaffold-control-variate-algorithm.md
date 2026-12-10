# SCAFFOLD control-variate federated optimization algorithm

SCAFFOLD augments FedAvg with per-site control variates $c_m$ and a server control variate $c = \frac{1}{M}\sum_{m=1}^M c_m$, shifting each local gradient by $c - c_m$ so that local update directions align with the global gradient and eliminate client drift.

Given $M$ sites with equal weights $p_m = 1/M$, initial model $w^{(0)} \in \mathbb{R}^d$, initial control variates $c_m^{(0)} \in \mathbb{R}^d$ ($m = 1, \dots, M$) with $c^{(0)} = \frac{1}{M} \sum_{m=1}^M c_m^{(0)}$, local step size $\eta_l > 0$, server step size $\eta_g > 0$, local steps $K \ge 1$, and cohort size $S \in \{1, \dots, M\}$, **SCAFFOLD (Stochastic Controlled Averaging)** iterates for rounds $r = 0, \dots, R - 1$:

1. **Sample and broadcast:** sample a cohort $\mathcal{S}_r \subseteq \{1, \dots, M\}$ of size $S$ uniformly without replacement and broadcast $(w^{(r)}, c^{(r)})$ to each $m \in \mathcal{S}_r$.
2. **Variance-reduced local updates:** each $m \in \mathcal{S}_r$ sets $y_m^{(r, 0)} = w^{(r)}$ and performs $K$ drift-corrected local steps

$$
y_m^{(r, k)} = y_m^{(r, k-1)} - \eta_l\Bigl(g_m\bigl(y_m^{(r, k-1)}; \xi_m^{(r, k-1)}\bigr) - c_m^{(r)} + c^{(r)}\Bigr), \qquad k = 1, \dots, K.
$$

3. **Control-variate update:** each active site $m \in \mathcal{S}_r$ updates its local control variate either by a fresh local gradient evaluation $c_m^{(r+1)} = g_m(w^{(r)})$ (Option I) or by reusing the local trajectory average (Option II)

$$
c_m^{(r+1)} = c_m^{(r)} - c^{(r)} + \frac{1}{K \eta_l}\bigl(w^{(r)} - y_m^{(r, K)}\bigr),
$$

while inactive sites keep $c_m^{(r+1)} = c_m^{(r)}$. Each $m \in \mathcal{S}_r$ sends $(\Delta y_m^{(r)}, \Delta c_m^{(r)}) = (y_m^{(r, K)} - w^{(r)},\, c_m^{(r+1)} - c_m^{(r)})$ to the server.
4. **Server update:**

$$
w^{(r+1)} = w^{(r)} + \frac{\eta_g}{S} \sum_{m \in \mathcal{S}_r} \Delta y_m^{(r)}, \qquad c^{(r+1)} = c^{(r)} + \frac{1}{M} \sum_{m \in \mathcal{S}_r} \Delta c_m^{(r)},
$$

which maintains the exact invariant $c^{(r)} = \frac{1}{M} \sum_{m=1}^M c_m^{(r)}$ at every round $r$.

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Proof depends on

- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic controlled averaging for federated learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119 (2020), 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html), Section 4, Algorithm 1.
