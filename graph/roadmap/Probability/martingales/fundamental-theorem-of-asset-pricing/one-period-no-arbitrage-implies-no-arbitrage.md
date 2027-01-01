# Conditional one-period no arbitrage implies multi-period no arbitrage

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t=0}^T, \mathbb P)$ be a filtered probability space with
finite horizon $T \in \mathbb N$, and let $S = (S_t)_{t=0}^T$ be an adapted process in
$\mathbb R^d$. Using the notions of self-financing strategy, cumulative gains $G_t(H)$, and
arbitrage from
[multi-period no arbitrage implies conditional one-period no arbitrage](no-arbitrage-implies-one-period-no-arbitrage.md),
suppose that for every $t \in \{1, \dots, T\}$ there is
[no arbitrage given $\mathcal F_{t-1}$](conditional-one-period-ftap.md) for the increment
$S_t - S_{t-1}$. Then there is no multi-period arbitrage.

When $T = 0$, $G_0(H) = 0$ identically, so no strategy has $\mathbb P(G_0(H) > 0) > 0$.

## Depends on

- [Conditional one-period fundamental theorem of asset pricing](conditional-one-period-ftap.md)
  (the definition of no arbitrage given a $\sigma$-field)
- [Multi-period no arbitrage implies conditional one-period no arbitrage](no-arbitrage-implies-one-period-no-arbitrage.md)
  (the definitions of self-financing strategy, cumulative gains, and arbitrage)

## Proof depends on

None.

## Sources

The implication and its proof are derived here. The reference below is for the model and
comparison only.

- H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, de Gruyter,
  Section 5.2 (not read; unverified).
