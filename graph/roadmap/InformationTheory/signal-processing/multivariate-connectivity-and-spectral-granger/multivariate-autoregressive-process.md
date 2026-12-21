# Multivariate autoregressive MVAR(p) process and companion matrix

A $d$-channel multivariate autoregressive process of order $p$ expresses each vector sample as a linear combination of its $p$ preceding lags plus serially uncorrelated innovations; its coefficient matrices also define a characteristic matrix polynomial and a $dp \times dp$ companion matrix.

**Definition.** Let $d \ge 1$ be the number of channels and $p \ge 1$ the model order. Given real coefficient matrices $A_1, \dots, A_p \in \mathbb{R}^{d \times d}$ and a $d$-dimensional white-noise innovation sequence $\{\varepsilon_t\}_{t \in \mathbb{Z}}$ satisfying $\mathbb{E}[\varepsilon_t] = 0$ and $\mathbb{E}[\varepsilon_t \varepsilon_s^{\mathsf{T}}] = \delta_{ts}\,\Sigma$ with symmetric positive-definite innovation covariance $\Sigma \succ 0$, a **multivariate autoregressive process of order $p$**, written $\mathrm{MVAR}(p)$ (or $\mathrm{VAR}(p)$), is a stochastic process $\{X_t\}_{t \in \mathbb{Z}}$ in $\mathbb{R}^d$ satisfying

$$
X_t = \sum_{k=1}^p A_k X_{t-k} + \varepsilon_t \qquad (t \in \mathbb{Z}).
$$

Its **characteristic matrix polynomial** is $A(z) = I_d - \sum_{k=1}^p A_k z^k$ ($z \in \mathbb{C}$). Its **companion matrix** $\mathbf{A} \in \mathbb{R}^{dp \times dp}$ has $p$ block rows and $p$ block columns, with blocks of size $d \times d$. For $1 \le j \le p$, block $(1, j)$ is $A_j$. For $1 \le j < p$, block $(j+1, j)$ is $I_d$. All other blocks are zero.

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Autocovariance of the causal AR(1) process](../../../Probability/markov-chains/autoregressive-processes/autocovariance-of-a-causal-ar1-process.md)

## Sources

- H. Lütkepohl, *New Introduction to Multiple Time Series Analysis*, Springer, 2005, Section 2.1, [doi:10.1007/978-3-540-27752-1](https://doi.org/10.1007/978-3-540-27752-1).
- P. J. Brockwell and R. A. Davis, *Time Series: Theory and Methods*, 2nd ed., Springer, 1991, Section 11.3, [doi:10.1007/978-1-4419-0320-4](https://doi.org/10.1007/978-1-4419-0320-4).
- E. Herbst, *ECON 616: Lecture Four: VARs*, lecture notes, Georgetown University, web page dated 13 March 2025, section *Some Theoretical Properties of VARs*, the first companion-form display, <https://edherbst.net/teaching/georgetown/lectures/lecture-four-vars/>.
