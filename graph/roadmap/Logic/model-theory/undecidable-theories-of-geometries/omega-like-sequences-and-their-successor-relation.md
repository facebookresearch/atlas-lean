# ω-like sequences and their successor relation

Let $n\ge 1$ be an integer and let $T\subseteq\mathbb R^n$. Write $\beta$ for Euclidean betweenness restricted to $T$ and $\beta^*$ for its strict version, which excludes equality of the middle point with either endpoint.

A discretely infinite sequence $P$ in $T$ with a zero-point is *ω-like* if it satisfies the following condition. For every $r\in T$, if there are $a,b\in P\setminus\{r\}$ with $\beta(a,r,b)$, then there are $a',b'\in P\setminus\{r\}$ with $\beta(a',r,b')$ such that no $v\in P\setminus\{r\}$ satisfies $\beta^*(a',v,b')$. In particular, the condition must hold for points $r$ of the ambient set whether or not they belong to $P$.

For an ω-like sequence $P$, two points $u,v\in P$ are *adjacent* if $u\ne v$ and no $w\in P$ satisfies $\beta^*(u,w,v)$. The *successor relation* $E\subseteq P\times P$ consists of the pairs $(u,v)$ such that $u$ and $v$ are adjacent and $\beta(z,u,v)$ holds for some zero-point $z$ of $P$.

## Depends on

- [Discretely infinite sequences](discretely-infinite-sequences.md)

## Sources

- A. Kuusisto, J. Meyers and J. Virtema, “Undecidable First-Order Theories of Affine Geometries,” *Logical Methods in Computer Science* 9(4:26), 2013, <https://arxiv.org/pdf/1310.8200v3>, §4.1, Definition 4.4 (p. 11) and Definition 4.6 (p. 12).
