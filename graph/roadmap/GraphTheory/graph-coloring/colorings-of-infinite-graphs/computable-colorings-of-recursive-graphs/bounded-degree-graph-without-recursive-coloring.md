# A bounded-degree highly recursive graph with no recursive n-coloring

For every integer $n\ge 3$ there is a highly recursive graph $G$ in which every vertex has at most $\lfloor (3n-1)/2\rfloor$ neighbors, such that $G$ has a proper $n$-coloring but no computable proper $n$-coloring:

$$
\chi(G)\le n<\chi_r(G).
$$

For $n\ge 3$ the degree bound satisfies $\lfloor (3n-1)/2\rfloor\le 2n-2$, with equality only for $n=3$.

## Proof sketch

Let $H$ be the [graph of maximum degree two with no recursive 2-coloring](degree-two-graph-without-recursive-two-coloring.md), with vertices $p=(z,m,k)$. Call a label $i<n$ low if $i<n/2$ and high otherwise. The vertices of $G$ are the pairs $(p,i)$ with $p$ a vertex of $H$ and $i<n$, where only low labels are used when $k=2$. The pairs over one vertex $p$ form a clique. For consecutive vertices $(z,m,k)$ and $(z,m+1,k)$ of a path, each high label over the first is joined to each low label over the second. For $k\in\{0,1\}$, each high label over $(z,m,k)$ is joined to each label over $(z,m,2)$ when the latter is a vertex. High labels over $(z,m,0)$ are joined to high labels over $(z,m,1)$ when neither $(z,m,2)$ nor the next vertices $(z,m+1,k)$ exist. These are Schmerl's conditions (1) to (4), p. 827. These rules are decidable, and the neighbors of a vertex can be listed, so $G$ is highly recursive. A vertex has at most $3r-1$ neighbors when $n=2r$ and at most $3r+1$ when $n=2r+1$.

Given a proper 2-coloring $\psi$ of $H$, color $(p,i)$ with $i$, except that $(p,i)$ gets $n-1-i$ when $p=(z,m,1)$ and $\psi(p)\ne\psi((z,m,0))$. This is a proper $n$-coloring of $G$. Conversely, from any proper $n$-coloring $c$ of $G$, compare the sets of colors that $c$ gives to the low labels over $(z,m,0)$ and over $(z,m,1)$. Together with the parities of $m$ and $k$, this comparison defines a proper 2-coloring of $H$ that is computable from $c$ (pp. 827–828). Since $H$ has no computable proper 2-coloring, $G$ has no computable proper $n$-coloring.

## Depends on

- [Highly recursive graphs](highly-recursive-graphs.md)
- [The recursive chromatic number](recursive-chromatic-number.md)

## Proof depends on

- [A highly recursive graph of maximum degree two with no recursive 2-coloring](degree-two-graph-without-recursive-two-coloring.md)

## Sources

- J. H. Schmerl, [Recursive colorings of graphs](https://doi.org/10.4153/CJM-1980-062-7), *Canadian Journal of Mathematics* 32 (1980), no. 4, 821–830, §3, pp. 827–828: the graph $G_n$ for $n\ge 3$, its degree bound, its $n$-coloring and the absence of a recursive $n$-coloring. Schmerl presents it as a modification of Bean's example and compares its bound with the bound $2n-2$ of that example, an improvement whenever $n\ge 4$ (p. 827).
