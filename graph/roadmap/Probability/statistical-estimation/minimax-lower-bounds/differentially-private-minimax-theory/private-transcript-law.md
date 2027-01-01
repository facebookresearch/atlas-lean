# Law of the private transcript

Let $\mathcal{X}$ and $\mathcal{Z}_1, \dots, \mathcal{Z}_n$ be measurable spaces, and let $Q = (Q_1, \dots, Q_n)$ be a family of kernels, $Q_i$ from $\mathcal{X} \times \mathcal{Z}_1 \times \dots \times \mathcal{Z}_{i-1}$ to $\mathcal{Z}_i$, such as a [sequentially interactive locally private channel](sequential-ldp-channel.md). For raw data $x = (x_1, \dots, x_n) \in \mathcal{X}^n$, define measures $K_i(\cdot \mid x)$ on $\mathcal{Z}_1 \times \dots \times \mathcal{Z}_i$ in turn. The measure $K_0(\cdot \mid x)$ is the point mass at the empty tuple, and for $1 \le i \le n$ and measurable $S$,

$$
K_i(S \mid x) = \int Q_i\bigl(\{z_i : (z_{1:i-1}, z_i) \in S\} \bigm| x_i, z_{1:i-1}\bigr)\, dK_{i-1}(z_{1:i-1} \mid x).
$$

So $K_n(\cdot \mid x)$ is the law of the releases $(Z_1, \dots, Z_n)$ given the raw data $x$, where $Z_i$ is drawn from $Q_i(\cdot \mid x_i, Z_{1:i-1})$. For a probability measure $P$ on $\mathcal{X}$ with $n$-fold product $P^n$, the *law of the private transcript* is the measure

$$
M_Q^n(P)(S) = \int_{\mathcal{X}^n} K_n(S \mid x)\, dP^n(x)
$$

on $\mathcal{Z}_1 \times \dots \times \mathcal{Z}_n$, the law of $Z_{1:n}$ when $X_1, \dots, X_n$ are independent with law $P$.

When every $Q_i$ is a Markov kernel, as for a private channel, $M_Q^n(P)$ is a probability measure. The definition covers arbitrary kernels, with one convention: if the kernel $(x, z_{1:i-1}) \mapsto Q_i(\cdot \mid x_i, z_{1:i-1})$ on $\mathcal{X}^n \times \mathcal{Z}_1 \times \dots \times \mathcal{Z}_{i-1}$ is not s-finite (a countable sum of uniformly bounded kernels), then $K_i = 0$.

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 2.1–2.3.
