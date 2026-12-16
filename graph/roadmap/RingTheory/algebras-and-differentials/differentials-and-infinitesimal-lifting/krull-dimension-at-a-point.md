# Krull dimension at a point

Let $X$ be a [topological space](../../../Topology/topological-spaces/topological-space.md). A closed subset $Z\subseteq X$ is irreducible if it is nonempty and is not the union of two closed subsets of $X$ each different from $Z$. A chain of irreducible [closed](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md) subsets of $X$ is a sequence $Z_0 \subset Z_1 \subset \ldots \subset Z_n \subset X$ with each $Z_i$ closed and irreducible and $Z_i \neq Z_{i+1}$ for $i = 0, \ldots, n - 1$. The length of such a chain is the integer $n$. The dimension, more precisely the Krull dimension, $\dim(X)$ of $X$ is the element of $\{-\infty, 0, 1, 2, \ldots, \infty\}$ defined by

$$\dim(X) = \sup\{ \text{lengths of chains of irreducible closed subsets} \}.$$

Let $x \in X$. The Krull dimension of $X$ at $x$ is

$$\dim_x(X) = \min\{ \dim(U) \mid x \in U \subset X \text{ open} \},$$

the minimum of $\dim(U)$ where $U$ runs over the open neighbourhoods of $x$ in $X$.

## Depends on

- [Topological space](../../../Topology/topological-spaces/topological-space.md)
- [Closed set](../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md)

## Proof depends on

None.

## Expansion


## Sources

- The Stacks Project, version a04446e (28 July 2026), Section 5.10 (Krull dimension), Definition 5.10.1, <https://stacks.math.columbia.edu/tag/0055>.
