# Bounded continuous tests for the simplex Wright–Fisher generator

Let $K\ge 2$ be an integer, $Q=(q_{ij})$ a real $K\times K$ matrix with nonnegative off-diagonal entries and zero row sums, and $\sigma_1,\ldots,\sigma_K\in\mathbb R$. Write $\Delta=\{x\in[0,1]^K:\sum_i x_i=1\}$. A test $g$ on $\Delta$ is the restriction of some $f\in C^2(\mathbb R^K,\mathbb R)$. For the Wright–Fisher generator $L$ with mutation matrix $Q$ and genic selection $\sigma$, both $g$ and $Lg$ are bounded and continuous on $\Delta$, including its faces.

Indeed, for **every** such extension $f$ the generator on $\Delta$ is given by

$$Lg(x)=\tfrac12\sum_{i,j=1}^K x_i(\delta_{ij}-x_j)\,\partial_i\partial_j f(x)+\sum_{i=1}^K\left(\sum_{j=1}^K x_j q_{ji}+x_i\Bigl(\sigma_i-\sum_{j=1}^K\sigma_j x_j\Bigr)\right)\partial_i f(x),$$

where $\delta_{ij}$ is the Kronecker delta. Each coefficient is a polynomial and the displayed derivatives of the ambient $f$ are continuous. Thus the two restrictions are continuous on the compact simplex, where their absolute values attain finite maxima. It is the *weighted sum* in the generator formula, not each ambient partial derivative separately, that depends only on $g$.

## Depends on

- [Generator of the $K$-allele Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)

## Proof depends on

- [Compactness of the standard simplex](../../../Analysis/convex-analysis-and-variations/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Extreme value theorem](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Sources

- A. D. Barbour, S. N. Ethier and R. C. Griffiths, “A transition function expansion for a diffusion model with selection,” *Annals of Applied Probability* **10** (2000), [§1, (1.1)–(1.2) and the domain immediately following](https://doi.org/10.1214/aoap/1019737667). In (1.2) take mutation matrix $Q$ and diploid coefficients $\sigma_{ij}=\sigma_i+\sigma_j$ to obtain the displayed genic drift.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), [Chapter 10, §1](https://doi.org/10.1002/9780470316658), on the Wright–Fisher diffusion.
