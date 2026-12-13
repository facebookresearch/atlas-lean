# From finite Hegselmann–Krause clusters to a stationary renewal model

In 2007, Blondel, Hendrickx and Tsitsiklis described a numerical observation: with many agents on the line and confidence radius $R$, the final clusters in their experiments had inter-cluster distances “roughly equal to $2R$.” Their Figure 1 starts agents equally spaced on bounded intervals. The [finite convergence result](../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/hegselmann-krause-finite-time-convergence-and-clustering.md) guarantees that distinct final locations are more than $R$ apart; it does not select $2R$. The authors' word “roughly” does not prescribe an error bound, a sampling rule for a gap, or a mode of convergence.

Dey, Etesami and Gopalan pose a different experiment for their [strong $2R$ conjecture](strong-2r-conjecture-for-hk-cluster-locations-and-sizes.md). Instead of adding agents on a bounded interval, they start on the whole real line and increase the intensity. There are no endpoints. Here is the setup of their conjecture.

**Start.** For each finite, deterministic intensity $\lambda>0$, let $\Xi_\lambda^{(0)}$ be a simple stationary renewal process on $\mathbb R$. The authors assume that its renewal gap law has a density.

**Index the points.** The point at the least strictly positive location has index $0$. Number the points to its right $1,2,\ldots$ and those to its left $-1,-2,\ldots$, starting with its nearest neighbor on each side.

**Update.** Set $R=1$. Write $x_i(t)=\Xi_{\lambda,i}^{(t)}$. At integer times $t\geq 0$, put $N_i(t)=\{j\in\mathbb Z:|x_j(t)-x_i(t)|\leq 1\}$ and update all the points simultaneously:

$$
x_i(t+1)=\frac{1}{|N_i(t)|}\sum_{j\in N_i(t)}x_j(t).
$$

Thus a point counts itself, a point at distance exactly one counts, and several points at the same location count separately. This is the [finite averaging rule](../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/hegselmann-krause-bounded-confidence-model.md) applied to neighborhoods on the line.

**Read out the clusters.** In the terminal configuration considered in the conjecture, a cluster consists of co-located points with no point at another location within their common unit ball. Its location is that single position; its size counts all points there. The time limit is taken at fixed $\lambda$, before the high-intensity limit.

## Depends on

- [Hegselmann–Krause bounded-confidence opinion model](../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/hegselmann-krause-bounded-confidence-model.md)
- [Finite-time convergence and clustering in Hegselmann–Krause dynamics](../../Dynamics/topological-symbolic-dynamics/opinion-and-coordination-dynamics/hegselmann-krause-finite-time-convergence-and-clustering.md)

## Proof depends on

None. This is the historical observation and the setup of a conjecture.

## Sources

- V. D. Blondel, J. M. Hendrickx and J. N. Tsitsiklis, [“On the 2R conjecture for multi-agent systems”](https://perso.uclouvain.be/vincent.blondel/publications/07BHT-2R.pdf), *European Control Conference* (2007), pp. 874–881, abstract, §I, Fig. 1 and §II-A, Fact 1.
- P. S. Dey, S. R. Etesami and A. S. Gopalan, [“The 2R-conjecture for the Hegselmann–Krause model: a proof in expectation and new directions”](https://arxiv.org/abs/2508.08299v1), arXiv:2508.08299v1 (2025), §1 (clusters), §§2.1–2.2 (processes, indexing and closed balls), §§3.1–3.3 (model and conjectures).
