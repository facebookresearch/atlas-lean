# Non-interactive channels

Let $\mathcal{X}$ and $\mathcal{Z}_1, \dots, \mathcal{Z}_n$ be measurable spaces, and let $Q = (Q_1, \dots, Q_n)$ be a family of kernels, $Q_i$ from $\mathcal{X} \times \mathcal{Z}_1 \times \dots \times \mathcal{Z}_{i-1}$ to $\mathcal{Z}_i$. The family is *non-interactive* if no $Q_i$ depends on the earlier releases: for every $i$, every $x \in \mathcal{X}$ and all histories $z_{1:i-1}, z'_{1:i-1} \in \mathcal{Z}_1 \times \dots \times \mathcal{Z}_{i-1}$,

$$
Q_i(\cdot \mid x, z_{1:i-1}) = Q_i(\cdot \mid x, z'_{1:i-1}).
$$

This condition does not include privacy. The non-interactive $\varepsilon$-LDP channels, written $\mathcal{Q}_{\varepsilon, \mathrm{ni}}$, are the [sequentially interactive $\varepsilon$-LDP channels](sequential-ldp-channel.md) that satisfy it. With at most one respondent every family is non-interactive, since the only history is empty.

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 2.1–2.3.
