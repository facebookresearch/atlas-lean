# Multivariate autoregressive MVAR(p) process and companion matrix

A $d$-channel multivariate autoregressive process of order $p$ expresses each vector sample as a linear combination of its $p$ preceding lags plus serially uncorrelated innovations, equivalently rewritten as a first-order system via its $dp \times dp$ companion matrix.

**Definition.** Let $d \ge 1$ be the number of channels and $p \ge 1$ the model order. Given real coefficient matrices $A_1, \dots, A_p \in \mathbb{R}^{d \times d}$ and a $d$-dimensional white-noise innovation sequence $\{\varepsilon_t\}_{t \in \mathbb{Z}}$ satisfying $\mathbb{E}[\varepsilon_t] = 0$ and $\mathbb{E}[\varepsilon_t \varepsilon_s^{\mathsf{T}}] = \delta_{ts}\,\Sigma$ with symmetric positive-definite innovation covariance $\Sigma \succ 0$, a **multivariate autoregressive process of order $p$**, written $\mathrm{MVAR}(p)$ (or $\mathrm{VAR}(p)$), is a stochastic process $\{X_t\}_{t \in \mathbb{Z}}$ in $\mathbb{R}^d$ satisfying

$$
X_t = \sum_{k=1}^p A_k X_{t-k} + \varepsilon_t \qquad (t \in \mathbb{Z}).
$$

Its **characteristic matrix polynomial** is $A(z) = I_d - \sum_{k=1}^p A_k z^k$ ($z \in \mathbb{C}$), and its **$dp \times dp$ companion matrix** is

$$
\mathbf{A} = \begin{pmatrix} A_1 & A_2 & \cdots & A_{p-1} & A_p \\ I_d & 0 & \cdots & 0 & 0 \\ 0 & I_d & \cdots & 0 & 0 \\ \vdots & \vdots & \ddots & \vdots & \vdots \\ 0 & 0 & \cdots & I_d & 0 \end{pmatrix} \in \mathbb{R}^{dp \times dp},
$$

which converts the order-$p$ recursion into the first-order recursion $\mathbf{X}_t = \mathbf{A}\mathbf{X}_{t-1} + \mathbf{E}_t$ for $\mathbf{X}_t = (X_t^{\mathsf{T}}, \dots, X_{t-p+1}^{\mathsf{T}})^{\mathsf{T}}$ and $\mathbf{E}_t = (\varepsilon_t^{\mathsf{T}}, 0, \dots, 0)^{\mathsf{T}} \in \mathbb{R}^{dp}$.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Autocovariance of the causal AR(1) process](../../../Probability/markov-chains/autoregressive-processes/autocovariance-of-a-causal-ar1-process.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005, Section 2.1, [doi:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1).
- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, Section 11.3, [doi:10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4).
