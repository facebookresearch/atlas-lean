# Exact d-separation equivalence of momentary conditioning in PCMCI

In a stationary causally sufficient time-series DAG with no contemporaneous edges, the direct edge $(i, t - \tau) \to (j, t)$ is absent if and only if $X_{t-\tau}^{(i)}$ and $X_t^{(j)}$ are conditionally independent given the lagged parents of both.

Let $(X, \mathcal{G})$ satisfy causal stationarity, causal sufficiency, the time-series causal Markov condition, and time-series faithfulness with maximum lag $\tau_{\max} \ge 1$ and no contemporaneous edges ($\tau = 0$). For each $u = (k, s) \in V \times \mathbb{Z}$, let $\mathcal{P}(u)$ denote the true lagged parent set of $u$ in $\mathcal{G}$. Fix any ordered pair $(i, j) \in V^2$ and lag $\tau \in \{1, \dots, \tau_{\max}\}$, and define the momentary conditioning set

$$
S_{i,j,\tau} = \bigl(\mathcal{P}(X_t^{(j)}) \setminus \{X_{t-\tau}^{(i)}\}\bigr) \cup \mathcal{P}(X_{t-\tau}^{(i)}).
$$

Then $(i, t - \tau) \to (j, t) \notin \mathcal{E}$ if and only if

$$
X_{t-\tau}^{(i)} \perp X_t^{(j)} \;\Big|\; S_{i,j,\tau}.
$$

## Depends on

- [Time-series causal Markov, faithfulness, and stationarity conditions](time-series-markov-and-faithfulness-conditions.md)
- [PCMCI two-stage conditional-independence discovery algorithm](pcmci-algorithm-specification.md)
- [Adjacent vertices are not d-separated](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/not-d-separated-of-adj.md)

## Proof depends on

- [Time-series causal Markov, faithfulness, and stationarity conditions](time-series-markov-and-faithfulness-conditions.md)
- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)
- [Adjacent vertices are not d-separated](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/not-d-separated-of-adj.md)

## Sources

- J. Runge, P. Nowack, M. Kretschmer, S. Flaxman, and D. Sejdinovic, *Detecting and quantifying causal associations in large nonlinear time series datasets*, Science Advances 5 (2019), eaau4996, [DOI:10.1126/sciadv.aau4996](https://doi.org/10.1126/sciadv.aau4996) ([PMC6881151](https://pmc.ncbi.nlm.nih.gov/articles/PMC6881151/)), Section 2.2 and Supplementary Material Section S3.2 (Theorem 1 and Lemma 2).
