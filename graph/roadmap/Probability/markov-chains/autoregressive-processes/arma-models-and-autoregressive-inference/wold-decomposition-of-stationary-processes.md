# Wold decomposition of weakly stationary processes

Every weakly stationary process with nonzero one-step prediction error splits uniquely into a one-sided moving average of its innovations and an uncorrelated deterministic part that is perfectly predictable from the remote past.

**Theorem (Wold decomposition).** Let $(X_t)_{t \in \mathbb{Z}}$ be a zero-mean weakly stationary process with values in $\mathbb{R}$ (or $\mathbb{C}$), let $\mathcal{M}_t = \overline{\operatorname{span}}\{X_s : s \le t\}$ in $L^2$, and suppose the one-step prediction error variance $\sigma^2 = \mathbb{E}|X_{t+1} - P_{\mathcal{M}_t} X_{t+1}|^2$ is positive. Then

$$
X_t = \sum_{j=0}^{\infty} \psi_j Z_{t-j} + V_t \quad \text{in } L^2,
$$

where: $Z_t = X_t - P_{\mathcal{M}_{t-1}} X_t$ is white noise with variance $\sigma^2$; $\psi_0 = 1$ and $\sum_j |\psi_j|^2 < \infty$ with $\psi_j = \mathbb{E}[X_t \overline{Z_{t-j}}]/\sigma^2$; $Z_t \in \mathcal{M}_t$; $\mathbb{E}[Z_s \overline{V_t}] = 0$ for all $s, t$; and $V_t \in \mathcal{M}_{-\infty} = \bigcap_s \mathcal{M}_s$ is deterministic. The sequences $(\psi_j)$, $(Z_t)$ and $(V_t)$ are uniquely determined.

## Expansion

The node needs: the Hilbert space $L^2$ of the process and the closed subspaces $\mathcal{M}_t$; the innovation $Z_t$ as the orthogonal projection residual and its orthogonality across times; the expansion of $P_{\mathcal{M}_t \ominus \mathcal{M}_{-\infty}} X_t$ in the orthonormal system $\{Z_{t-j}/\sigma\}_{j \ge 0}$, which spans $\mathcal{M}_t \ominus \mathcal{M}_{-\infty}$; stationarity, giving $\psi_j$ independent of $t$; and uniqueness from orthogonality. The operator-theoretic Wold decomposition of the backward shift isometry provides the same splitting abstractly.

## Depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Finite Wold decomposition](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/exists-wold-decomposition.md)

## Proof depends on

- [Autocovariance of the causal AR(1) process](../autocovariance-of-a-causal-ar1-process.md)
- [Finite Wold decomposition](../../../../Analysis/operator-theory/bounded-operators/wold-decomposition/exists-wold-decomposition.md)

## Sources

- P. J. Brockwell and R. A. Davis, "Time Series: Theory and Methods", *Springer*, 1991, Theorem 5.7.1, <https://doi.org/10.1007/978-1-4419-0320-4>.
