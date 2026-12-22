# Natural filtration of a family of functions

Let $\Omega$ be a measurable space, $\iota$ a preordered index set and, for each $i \in \iota$, $\beta_i$ a metrizable
topological space with its Borel σ-algebra and $u_i : \Omega \to \beta_i$ a strongly measurable function. The natural
filtration of $(u_i)_{i \in \iota}$ is the filtration $(\mathcal F_i)_{i \in \iota}$ on $\Omega$ with

$$\mathcal F_i = \bigvee_{j \le i} \sigma(u_j),$$

where $\sigma(u_j)$ is the σ-algebra of preimages under $u_j$ of the Borel sets of $\beta_j$: $\mathcal F_i$ is the least
σ-algebra for which every $u_j$ with $j \le i$ is measurable. Each $\mathcal F_i$ is contained in the σ-algebra of
$\Omega$, and $\mathcal F_i \subseteq \mathcal F_k$ whenever $i \le k$.

## Sources

- [Mathlib, `MeasureTheory.Filtration.natural`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean#L431-L440).
