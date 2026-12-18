# Bihierarchy implementation of random allocations

When allocation constraints form two nested families, every fractional allocation meeting integer bounds on those constraints is a lottery over integer allocations meeting the same bounds, generalizing the Birkhoff-von Neumann theorem.

**Setting.** Finite sets $N$ (agents) and $O$ (objects); an expected assignment is a matrix $X=(x_{ij})\in\mathbb{R}^{N\times O}$. A constraint structure is a family $\mathcal{H}$ of nonempty subsets of $N\times O$; with integer quotas $\underline{q}_S\le\overline{q}_S$ for $S\in\mathcal{H}$, $X$ is feasible if

$$
\underline{q}_S\le\sum_{(i,j)\in S}x_{ij}\le\overline{q}_S\qquad\text{for all } S\in\mathcal{H}.
$$

$\mathcal{H}$ is a hierarchy if any two of its sets are nested or disjoint, and a bihierarchy if $\mathcal{H}=\mathcal{H}_1\cup\mathcal{H}_2$ with $\mathcal{H}_1,\mathcal{H}_2$ disjoint hierarchies.

**Theorem (Budish, Che, Kojima and Milgrom 2013).** If $\mathcal{H}$ is a bihierarchy, then for all integer quotas every feasible $X$ can be written as $X=\sum_{k=1}^{K}\lambda_kX^k$ with $\lambda_k>0$, $\sum_k\lambda_k=1$, and each $X^k$ an integer matrix feasible for the same quotas. Conversely, they show that a constraint structure containing every singleton, row and column set which is not a bihierarchy fails this property for some quotas.

**Conventions.** Rows $\{i\}\times O$ and columns $N\times\{j\}$ with quotas $1$ give the Birkhoff-von Neumann theorem.

## Expansion

- The incidence matrix of a bihierarchy is totally unimodular, as it encodes a network flow through two laminar families.
- Hence the polytope of feasible matrices has integer vertices, and any feasible $X$ is a convex combination of feasible integer matrices.
- A constructive decomposition repeatedly rounds along cycles or paths in the associated flow network, keeping all constraint sums within their integer bounds.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Budish, Y.-K. Che, F. Kojima, P. Milgrom, Designing Random Allocation Mechanisms: Theory and Applications, American Economic Review 103 (2013), 585–623: [doi:10.1257/aer.103.2.585](https://doi.org/10.1257/aer.103.2.585).
