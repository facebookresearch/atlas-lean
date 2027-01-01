# Dubins-Spanier convexity of partition values

For finitely many nonatomic measures, the set of matrices recording what each measure assigns to each piece of a partition is compact and convex; hence divisions in any prescribed proportions exist and optimal partitions exist.

**Setting.** Let $(C,\mathcal{F})$ be a measurable space and $\mu_1,\dots,\mu_n$, $n\ge 1$, nonatomic probability measures on $\mathcal{F}$. For $k\ge 1$ a $k$-partition is a tuple $A=(A_1,\dots,A_k)$ of pairwise disjoint sets in $\mathcal{F}$ with union $C$, with value matrix

$$
M(A)=\big(\mu_i(A_j)\big)_{1\le i\le n,\ 1\le j\le k}\in\mathbb{R}^{n\times k}.
$$

Let $\mathcal{M}_k$ be the set of value matrices of all $k$-partitions.

**Theorem (Dubins and Spanier 1961).**

1. For every $k\ge 1$, $\mathcal{M}_k$ is a compact convex subset of $\mathbb{R}^{n\times k}$.
2. (Exact division.) For every $\alpha\in\mathbb{R}^k_{+}$ with $\sum_j\alpha_j=1$ there is a $k$-partition with $\mu_i(A_j)=\alpha_j$ for all $i,j$.
3. (Strict proportionality.) If $k=n\ge 2$ and the $\mu_i$ are not all equal, there is an $n$-partition with $\mu_i(A_i)>1/n$ for every $i$.
4. (Optimal partitions.) Every continuous function on $\mathcal{M}_k$ attains its maximum at the value matrix of some $k$-partition.

**Conventions.** Nonatomic means every set of positive measure contains a subset of strictly smaller positive measure. Pieces are measurable but need not be intervals or connected.

## Expansion

- Lyapunov's convexity theorem: the range of the nonatomic vector measure $(\mu_1,\dots,\mu_n)$ is compact and convex in $\mathbb{R}^n$.
- Extend to $k$ pieces by induction on $k$, splitting a piece with the Lyapunov property, to get convexity and compactness of $\mathcal{M}_k$.
- Exact division: write the target as $\sum_j\alpha_jE_j$, where $E_j$ is the value matrix of the partition giving all of $C$ to piece $j$, and use convexity.
- Strict proportionality: two distinct measures yield a two-piece split valued above one half by both; combining such splits by convexity raises every diagonal entry above $1/n$; item 4 follows from compactness.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. E. Dubins, E. H. Spanier, How to Cut A Cake Fairly, The American Mathematical Monthly 68 (1961), 1–17: [doi:10.2307/2311357](https://doi.org/10.2307/2311357).
