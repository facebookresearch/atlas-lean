# Moments of a linear matrix over a free algebra expand into traces of products

For integer matrices $A_1, \dots, A_d$, the coefficient of a word $z_{k_1} \cdots z_{k_n}$ in the $n$-th moment of $z_1 A_1 + \dots + z_d A_d$ is the trace of $A_{k_1} \cdots A_{k_n}$, and all moments have nonnegative coefficients exactly when every product of the $A_k$ has nonnegative trace.

Let $d, s \ge 1$ and $A_1, \dots, A_d \in \operatorname{Mat}_s(\mathbb{Z})$, and let

$$
A = z_1 A_1 + \dots + z_d A_d \in \operatorname{Mat}_s(\mathbb{Z}\langle z_1, \dots, z_d\rangle)
$$

be the matrix whose $(i, j)$ entry is the linear form $\sum_{k=1}^{d} (A_k)_{ij}\, z_k$ in the noncommuting variables $z_1, \dots, z_d$. Then for every $n \ge 1$ the $n$-th [moment](moment-membership-problem.md) of $A$ is

$$
\mu_n(A) = \operatorname{tr}(A^n) = \sum_{k_1, \dots, k_n = 1}^{d} \operatorname{tr}(A_{k_1} A_{k_2} \cdots A_{k_n})\, z_{k_1} z_{k_2} \cdots z_{k_n}.
$$

For every $n \ge 1$, the coefficient of each word $z_{k_1} \cdots z_{k_n}$ of length $n$ in $\mu_n(A)$ is $\operatorname{tr}(A_{k_1} \cdots A_{k_n})$, and every word of another length has coefficient $0$ in $\mu_n(A)$. Moreover, $\mu_n(A) \in \mathcal{P}_{\mathrm{coeff}}$ for all $n \ge 0$ if and only if $\operatorname{tr}(A_{k_1} \cdots A_{k_n}) \ge 0$ for all $n \ge 1$ and all $k_1, \dots, k_n \in \{1, \dots, d\}$. The moment $\mu_0(A) = s$ lies in $\mathcal{P}_{\mathrm{coeff}}$ for every such $A$.

## Depends on

- [Moments of a matrix and the moment membership problem](moment-membership-problem.md): the moments $\mu_n$, the ring $\mathbb{Z}\langle z_1, \dots, z_d\rangle$ and the set $\mathcal{P}_{\mathrm{coeff}}$.

## Proof depends on

None.

## Sources

- G. De les Coves, J. Graf, A. Klingler and T. Netzer, "Positive moments forever: Undecidable and decidable cases", *Linear Algebra and its Applications* 722:255–275, 2025, doi:[10.1016/j.laa.2025.05.015](https://doi.org/10.1016/j.laa.2025.05.015), numbering of arXiv:2404.15053v2 ([arXiv](https://arxiv.org/abs/2404.15053v2)): the expansion of the moments of a matrix with linear entries in the proof of Theorem 24 (not read; unverified).
