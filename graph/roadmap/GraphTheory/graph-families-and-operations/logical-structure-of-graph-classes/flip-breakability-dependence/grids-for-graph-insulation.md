# Ordered and orderless insulators in a graph

Let $G$ be a simple undirected graph. For integers $n,h,k\ge 1$, use pairwise disjoint cells $A_{it}\subseteq V(G)$ with columns $1\le i\le n$ and rows $1\le t\le h$. A cell may be empty. Write $A$ for their union and $A^\circ$ for the union excluding columns $1,n$ and row $h$. Let $c$ be a coloring of $V(G)$ with at most $k$ colors, $F$ a symmetric relation on those colors, $G'$ the corresponding flip and $R$ a second, not necessarily symmetric, color relation. Write $B_s^H(x)$ for all vertices reachable from $x$ by at most $s$ edges in a graph $H$, including $x$.

An insulator of height $h$ and cost at most $k$ consists of these data and one of two tags, with the corresponding requirements below.

**Orderless.** In every column $i$ there is a vertex $a_i$ such that $\bigcup_{u=1}^t A_{iu}=B_{t-1}^{G'}(a_i)$ for all $1\le t\le h$. There is no further condition on $R$.

**Ordered.** All of the following hold:

1. Different rows use disjoint sets of colors. Each vertex of $A_{it}$ for $t>1$ has a neighbor in $A_{i,t-1}$ in $G'$.
2. For every $v\notin A$ and each color, $v$ is adjacent in $G$ to all or none of the vertices of that color in $A^\circ$.
3. Take $u\in A_{it}$ with $t<h$ and $v\in A_{js}$. In $G'$ they are nonadjacent if $u\in A^\circ$ and $|s-t|>1$, or if $j<i$ and $s=t-1$, or if $j>i$ and $s=t+1$.
4. For the same $u,v$, if $j>i+1$ and $s\in\{t,t-1\}$, adjacency in $G$ is equivalent to $(c(u),c(v))\in R$. If $j<i-1$ and $s\in\{t,t+1\}$, it is equivalent to $(c(v),c(u))\in R$.
5. For some integer $0\le d<h$ and some $k$-flip $H$ of $G$, the balls $B_d^H(v)$ for distinct vertices $v$ in row $1$ are pairwise disjoint. There are choices $b(v)\in B_d^H(v)$, vertices $z_i\in V(G)$ and one fixed comparison $\diamond$ chosen from $\le$ and $\ge$ such that for every $v\in A_{j1}$ and every $i$, adjacency of $z_i$ and $b(v)$ in $G$ is equivalent to $i \diamond j$.

## Depends on

- [Flips on a bounded vertex partition](k-flips.md)

## Sources

- J. Dreier, N. Mählmann and S. Toruńczyk, [*Flip-Breakability: A Combinatorial Dichotomy for Monadically Dependent Graph Classes*](https://arxiv.org/pdf/2403.15201v2), full version, arXiv:2403.15201v2 (2024), §4, p. 15 (graphs and flips), and §5, Definitions 5.1–5.2, pp. 18–20. Conference edition: [STOC 2024](https://doi.org/10.1145/3618260.3649739), pp. 1550–1560, read in the open copy in the [TU Wien repository](https://repositum.tuwien.at/handle/20.500.12708/208531): §3, p. 1556, which describes insulators informally and defers their definition to the full version.
