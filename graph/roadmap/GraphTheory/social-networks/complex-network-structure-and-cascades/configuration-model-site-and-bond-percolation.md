# Site and bond percolation on configuration-model networks

On a configuration model $\mathrm{CM}_n(\mathbf{d})$, **bond percolation** keeps each edge with probability $\phi$ and **site percolation** keeps each degree-$k$ vertex with probability $\pi_k$ (uniformly $\phi$). Conditional on retained degrees, both remain configuration models.

## Definition

Let $G = \mathrm{CM}_n(\mathbf{d})$ be an undirected configuration model on $\{1, \dots, n\}$ and fix $\phi \in [0, 1]$.

1. **Bond percolation** $G^{\mathrm{bond}}(\phi)$ is the spanning subgraph obtained by keeping each edge of $G$ independently with probability $\phi$ and deleting it with probability $1 - \phi$.
2. **Uniform and degree-dependent site percolation.** Given a retention profile $\pi = (\pi_k)_{k \ge 0} \in [0, 1]^{\mathbb{Z}_{\ge 0}}$, **degree-dependent site percolation** $G^{\mathrm{site}}(\pi)$ is the induced subgraph obtained by retaining each vertex of degree $k$ independently with probability $\pi_k$ and deleting all other vertices with their incident edges; uniform site percolation $G^{\mathrm{site}}(\phi)$ is the special case $\pi_k \equiv \phi$.

Conditional on the realized retained degrees, both bond percolation and site percolation remain configuration models (Janson 2009). For an asymptotic degree distribution $(p_k)_{k \ge 0}$ with $\langle k \rangle \in (0, \infty)$, the uniform-percolation exploration map is

$$
G_1^{(\phi)}(z) = 1 - \phi + \phi\, G_1(z) \qquad (z \in [0, 1]),
$$

with derivative $\phi\, G_1'(1^-)$ at $z = 1^-$, while degree-dependent site percolation has heterogeneous exploration branching mean

$$
R(\pi) = \frac{1}{\langle k \rangle} \sum_{k=1}^\infty k(k - 1)\, \pi_k\, p_k.
$$

Write $|\mathcal{C}_1(G^{\mathrm{bond}}(\phi))|$ and $|\mathcal{C}_1(G^{\mathrm{site}}(\phi))|$ for the largest connected component sizes of the percolated graphs.

## Depends on

- [Undirected configuration model](undirected-configuration-model.md)
- [Excess degree distribution and generating functions](excess-degree-distribution.md)

## Proof depends on

None.

## Sources

- D. S. Callaway, M. E. J. Newman, S. H. Strogatz, and D. J. Watts, ["Network robustness and fragility: Percolation on random graphs"](https://doi.org/10.1103/PhysRevLett.85.5468), *Physical Review Letters* 85 (2000), no. 25, 5468–5471.
- S. Janson, ["On percolation in random graphs with given vertex degrees"](https://doi.org/10.1214/EJP.v14-603), *Electronic Journal of Probability* 14 (2009), paper no. 5, 86–118, Sections 2–3.
