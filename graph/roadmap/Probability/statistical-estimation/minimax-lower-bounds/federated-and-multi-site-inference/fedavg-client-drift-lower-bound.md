# Client drift lower bound for FedAvg under heterogeneity

Under non-i.i.d. site objectives with bounded gradient dissimilarity $G > 0$, even deterministic full-participation FedAvg with server step size $\eta_g = 1$ ($\sigma = 0$, $S = M$) and $K \ge 2$ local steps suffers client drift with worst-case strongly convex suboptimality $\Omega(\min\{F(w^{(0)}) - F(w^*),\, G^2 / (\mu R^2)\})$ after $R$ communication rounds.

Let $\mu > 0$ and $G > 0$. Consider $M = 2$ sites with equal weights $p_1 = p_2 = 1/2$, deterministic exact local gradients ($\sigma = 0$), and full participation ($S = M = 2$).

By Theorem II (formal version: Theorem VI, Appendix D.4) of Karimireddy et al. (2020), there exist two site objectives $F_1, F_2$ ($M = 2$, equal weights) whose average $F$ is $\mu$-strongly convex with unique minimizer $w^*$ and which satisfy assumption (A1) of that paper, such that FedAvg with server step size $\eta_g = 1$, any $K \ge 2$ local steps, local step sizes $\eta_r \le 1/\mu$ (possibly adaptive across rounds, fixed within a round for all sites), and a server update that is a convex combination of the site updates with non-adaptive weights obeys, for every $R \ge 1$,

$$
F(w^{(R)}) - F(w^*) = \Omega\!\left(\min\left\{F(w^{(0)}) - F(w^*),\; \frac{G^2}{\mu R^2}\right\}\right).
$$

## Depends on

- [Heterogeneous non-i.i.d. multi-site federated estimation model](federated-non-iid-multi-site-model.md)
- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Proof depends on

- [Federated Averaging (FedAvg / Local SGD) protocol](fedavg-local-sgd-algorithm.md)

## Sources

- S. P. Karimireddy, S. Kale, M. Mohri, S. Reddi, S. Stich, and A. T. Suresh, *SCAFFOLD: Stochastic controlled averaging for federated learning*, Proceedings of the 37th International Conference on Machine Learning (ICML 2020), PMLR 119 (2020), 5132–5143, [PMLR](https://proceedings.mlr.press/v119/karimireddy20a.html), Section 3.2 (Theorem II) and Appendix D.4 (Theorem VI).
