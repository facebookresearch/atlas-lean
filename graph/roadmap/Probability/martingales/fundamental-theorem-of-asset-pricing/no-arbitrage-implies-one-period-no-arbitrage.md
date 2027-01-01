# Multi-period no arbitrage implies conditional one-period no arbitrage

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t=0}^T, \mathbb P)$ be a filtered probability space with
finite horizon $T \in \mathbb N$, and let $S = (S_t)_{t=0}^T$ be an adapted process in
$\mathbb R^d$. A *self-financing strategy* is a predictable process $H = (H_t)_{t=1}^T$ in
$\mathbb R^d$, meaning that $H_t$ is $\mathcal F_{t-1}$-measurable for each
$t \in \{1, \dots, T\}$, with cumulative gains

$$
G_t(H) = \sum_{s=1}^t H_s \cdot (S_s - S_{s-1})
$$

for $t \in \{0, \dots, T\}$ (with $G_0(H) = 0$). An *arbitrage* is a self-financing strategy $H$
satisfying $G_T(H) \ge 0$ almost surely and $\mathbb P(G_T(H) > 0) > 0$.

If there is no arbitrage, then for every $t \in \{1, \dots, T\}$ there is
[no arbitrage given $\mathcal F_{t-1}$](conditional-one-period-ftap.md) for the one-period
increment $S_t - S_{t-1}$. When $T = 0$, the conclusion holds vacuously.

## Depends on

- [Conditional one-period fundamental theorem of asset pricing](conditional-one-period-ftap.md)
  (the definition of no arbitrage given a $\sigma$-field)

## Proof depends on

None.

## Sources

The implication and its proof are derived here. The reference below is for the model and
comparison only.

- H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, de Gruyter,
  Section 5.2 (not read; unverified).
