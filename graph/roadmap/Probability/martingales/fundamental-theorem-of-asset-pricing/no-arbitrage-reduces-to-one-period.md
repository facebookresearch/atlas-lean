# No arbitrage reduces to one-period no arbitrage

Let $(\Omega, \mathcal F, (\mathcal F_t)_{t=0}^T, \mathbb P)$ be a filtered probability space with finite horizon $T \in \mathbb N$ and let $S = (S_t)_{t=0}^T$ be an adapted process in $\mathbb R^d$. A self-financing strategy is a predictable process $H = (H_t)_{t=1}^T$ in $\mathbb R^d$, that is, $H_t$ is $\mathcal F_{t-1}$-measurable, with gains $G_t(H) = \sum_{s=1}^t H_s \cdot (S_s - S_{s-1})$. An arbitrage is an $H$ with $G_T(H) \ge 0$ almost surely and $\mathbb P(G_T(H) > 0) > 0$. Then there is no arbitrage if and only if, for every $t \in \{1, \dots, T\}$, there is [no arbitrage given $\mathcal F_{t-1}$](conditional-one-period-ftap.md) for the increment $S_t - S_{t-1}$.

## Expansion

Separate the easy direction, in which an arbitrage for one increment is used at one time only, from the converse, in which an arbitrage given $\mathcal F_{t-1}$ is taken at the least time $t$ at which the gains of an arbitrage are nonnegative and not almost surely zero. First compare the statement with the source cited below and complete its locator.

## Depends on

- [Conditional one-period fundamental theorem of asset pricing](conditional-one-period-ftap.md) (the definition of no arbitrage given a $\sigma$-field)

## Proof depends on

None.

## Sources

The equivalence is derived here. The proof is in the commit message. The following reference is for the model and comparison only.

- H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*, de Gruyter, Section 5.2 (not read; unverified).
