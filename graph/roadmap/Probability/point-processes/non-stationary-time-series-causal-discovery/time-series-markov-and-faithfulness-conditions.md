# Time-series causal Markov, faithfulness, and stationarity conditions

Constraint-based causal discovery on multivariate time series rests on time-order acyclicity, causal stationarity, causal sufficiency, and the Markov and faithfulness correspondences between $d$-separation in the full time-series DAG and conditional independence.

Let $V = \{1, \dots, d\}$ ($d \ge 1$) and let $X = (X_t)_{t \in \mathbb{Z}}$ be an $\mathbb{R}^d$-valued discrete-time stochastic process with maximum causal lag $\tau_{\max} \ge 1$. A **time-series causal graph** $\mathcal{G} = (V \times \mathbb{Z}, \mathcal{E})$ is a directed acyclic graph whose edges obey **time order**: every edge $(i, t - \tau) \to (j, t) \in \mathcal{E}$ satisfies $\tau \in \{0, 1, \dots, \tau_{\max}\}$ (and the contemporaneous subgraph at $\tau = 0$ is acyclic).

The pair $(X, \mathcal{G})$ satisfies:

1. **Causal stationarity** if $(i, t - \tau) \to (j, t) \in \mathcal{E}$ if and only if $(i, t' - \tau) \to (j, t') \in \mathcal{E}$ for all $t, t' \in \mathbb{Z}$, and all finite-dimensional conditional laws $\mathcal{L}(X_t^{(j)} \mid \mathrm{PA}_{\mathcal{G}}(X_t^{(j)}))$ are invariant under time translation;
2. **Causal sufficiency** if no unobserved stochastic process acts as a common cause of two or more observed components in $X$ (equivalently, the disturbances across distinct coordinates in $V \times \mathbb{Z}$ are mutually independent);
3. **Time-series causal Markov condition** if for every pair of nodes $u, v \in V \times \mathbb{Z}$ and finite separating set $S \subseteq (V \times \mathbb{Z}) \setminus \{u, v\}$, $d$-separation $u \perp_{\mathcal{G}} v \mid S$ implies conditional independence $X_u \perp X_v \mid X_S$;
4. **Time-series faithfulness** if the converse holds: $X_u \perp X_v \mid X_S$ implies $u \perp_{\mathcal{G}} v \mid S$.

Under causal stationarity and no contemporaneous edges, the lagged parent set $\mathcal{P}(X_t^{(j)}) = \{(i, t - \tau) : 1 \le \tau \le \tau_{\max},\, (i, t - \tau) \to (j, t) \in \mathcal{E}\}$ is finite and shift-invariant.

## Depends on

- [Structural vector autoregressive and SVARMA time-series DAG models](structural-var-and-svarma-dag-model.md)
- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)
- [Faithfulness to a DAG](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)
- [Regular conditional distribution](../../foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)

## Proof depends on

- [d-separation via moralization of ancestral graphs](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-moralization-criterion-for-d-separation/d-separated-iff-separated-by-moral-graph.md)
- [Faithfulness to a DAG](../../../ComputerScience/machine-learning/markov-properties-and-structure-learning/the-pc-adjacency-phase-over-an-abstract-independ/faithful.md)

## Sources

- J. Runge, P. Nowack, M. Kretschmer, S. Flaxman, and D. Sejdinovic, *Detecting and quantifying causal associations in large nonlinear time series datasets*, Science Advances 5 (2019), eaau4996, [DOI:10.1126/sciadv.aau4996](https://doi.org/10.1126/sciadv.aau4996) ([PMC6881151](https://pmc.ncbi.nlm.nih.gov/articles/PMC6881151/)), Section 2 and Supplementary Material Section S1.
- J. Peters, D. Janzing, and B. Schölkopf, *Elements of Causal Inference: Foundations and Learning Algorithms*, MIT Press (2017), [MIT Press](https://mitpress.mit.edu/9780262037310/elements-of-causal-inference/), Chapter 10, Section 10.2.
