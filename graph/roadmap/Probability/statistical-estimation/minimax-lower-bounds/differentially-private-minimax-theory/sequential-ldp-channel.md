# Sequentially interactive locally differentially private channels

Let $\mathcal{X}$ be a measurable space of data, $n \ge 0$ a number of respondents, $\varepsilon$ a real number and $\mathcal{Z}_1, \dots, \mathcal{Z}_n$ measurable spaces, which may differ from one respondent to another. Consider a family $Q = (Q_1, \dots, Q_n)$ in which $Q_i$ is a kernel from $\mathcal{X} \times \mathcal{Z}_1 \times \dots \times \mathcal{Z}_{i-1}$ to $\mathcal{Z}_i$: respondent $i$, holding the datum $x_i$ and seeing the earlier releases $z_{1:i-1} = (z_1, \dots, z_{i-1})$, releases a draw from $Q_i(\cdot \mid x_i, z_{1:i-1})$.

The family $Q$ is a *sequentially interactive $\varepsilon$-locally differentially private (LDP) channel* if every $Q_i$ is a Markov kernel, that is, every $Q_i(\cdot \mid x, z_{1:i-1})$ is a probability measure, and if for every $i$, every history $z_{1:i-1}$, every measurable $S \subseteq \mathcal{Z}_i$ and all $x, x' \in \mathcal{X}$,

$$
Q_i(S \mid x, z_{1:i-1}) \le e^{\varepsilon}\, Q_i(S \mid x', z_{1:i-1}).
$$

So for each fixed history, $x \mapsto Q_i(\cdot \mid x, z_{1:i-1})$ is $(\varepsilon, 0)$-[differentially private](../../../../ComputerScience/cryptography/differential-privacy/differentially-private.md) for the relation that makes every two inputs neighbours. The history of the first respondent is empty. Write $\mathcal{Q}_\varepsilon$ for the set of these channels. The intended range is $\varepsilon > 0$; for $\varepsilon < 0$ there is no such channel when $n \ge 1$ and $\mathcal{X}$ is nonempty.

## Sources

- J. C. Duchi, M. I. Jordan, and M. J. Wainwright, *Minimax optimal procedures for locally private estimation*, Journal of the American Statistical Association 113 (2018), 182–201, [DOI:10.1080/01621459.2017.1389735](https://doi.org/10.1080/01621459.2017.1389735), Section 2.1–2.3 (Definition 1).
