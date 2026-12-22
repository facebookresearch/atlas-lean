# PCMCI two-stage conditional-independence discovery algorithm

PCMCI discovers lagged causal graphs in high-dimensional autocorrelated time series in two stages: $\mathrm{PC}_1$ iteratively prunes candidate lagged parent sets to low dimension, and the MCI stage tests each candidate link conditioning on the parents of both endpoints.

Let $V = \{1, \dots, d\}$ ($d \ge 1$), let $\tau_{\max} \ge 1$ be a maximum lag horizon, and let $\mathrm{CI}(U, W \mid S; \alpha)$ denote a conditional-independence test at significance level $\alpha \in (0, 1)$ returning a test statistic $I(U; W \mid S)$ and $p$-value. For each target variable $X_t^{(j)}$ ($j \in V$), **PCMCI** proceeds in two stages:

1. **Stage 1 ($\mathrm{PC}_1$ Markov-set discovery).** Initialize the candidate lagged parent set to all lagged variables $\widehat{\mathcal{P}}_0(X_t^{(j)}) = \{X_{t-\tau}^{(i)} : i \in V,\, 1 \le \tau \le \tau_{\max}\}$. For increasing conditioning-set cardinality $p = 0, 1, 2, \dots$, sort the remaining candidates in decreasing order of their minimum absolute test statistic from previous rounds and test each $X_{t-\tau}^{(i)} \in \widehat{\mathcal{P}}(X_t^{(j)})$ against $X_t^{(j)}$ conditioned on the $p$ strongest remaining candidates in $\widehat{\mathcal{P}}(X_t^{(j)}) \setminus \{X_{t-\tau}^{(i)}\}$ at threshold $\alpha_{\mathrm{PC}} \in (0, 1)$, removing candidates that fail to reject independence, until $|\widehat{\mathcal{P}}(X_t^{(j)})| - 1 < p$. Denote the output superset by $\widehat{\mathcal{P}}(X_t^{(j)})$.

2. **Stage 2 (Momentary Conditional Independence, MCI).** For every ordered pair $(i, j) \in V^2$ and every lag $\tau \in \{1, \dots, \tau_{\max}\}$, test the **momentary conditional independence** hypothesis

$$
H_0(i, j, \tau) :\quad X_{t-\tau}^{(i)} \perp X_t^{(j)} \;\Big|\; \widehat{\mathcal{P}}(X_t^{(j)}) \setminus \{X_{t-\tau}^{(i)}\},\; \widehat{\mathcal{P}}_{p_X}(X_{t-\tau}^{(i)}),
$$

where $\widehat{\mathcal{P}}_{p_X}(X_{t-\tau}^{(i)})$ consists of the time-shifted $\mathrm{PC}_1$ parents of $X_{t-\tau}^{(i)}$ (optionally truncated to the top $p_X$ strongest parents). The extension **$\mathrm{PCMCI}^+$** augments Stage 2 to discover and orient contemporaneous edges ($\tau = 0$) using standard collider and Meek orientation rules while preserving lagged parent conditioning.

## Depends on

- [Time-series causal Markov, faithfulness, and stationarity conditions](time-series-markov-and-faithfulness-conditions.md)
- [PC adjacency phase with a d-separation oracle](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/pc-adjacency-dsep-oracle.md)

## Proof depends on

- [Time-series causal Markov, faithfulness, and stationarity conditions](time-series-markov-and-faithfulness-conditions.md)

## Sources

- J. Runge, P. Nowack, M. Kretschmer, S. Flaxman, and D. Sejdinovic, *Detecting and quantifying causal associations in large nonlinear time series datasets*, Science Advances 5 (2019), eaau4996, [DOI:10.1126/sciadv.aau4996](https://doi.org/10.1126/sciadv.aau4996) ([PMC6881151](https://pmc.ncbi.nlm.nih.gov/articles/PMC6881151/)), Section 2 and Supplementary Algorithms S1–S2.
- J. Runge, *Discovering contemporaneous and lagged causal relations in autocorrelated nonlinear time series datasets*, Proceedings of the 36th Conference on Uncertainty in Artificial Intelligence (UAI 2020), PMLR 124 (2020), 1388–1397, [PMLR](https://proceedings.mlr.press/v124/runge20a.html), Section 3.
