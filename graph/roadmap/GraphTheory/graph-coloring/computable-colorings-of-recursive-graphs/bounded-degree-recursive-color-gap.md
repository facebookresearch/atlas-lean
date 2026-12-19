# Bounded degree can force one extra recursive color

For every integer $k\ge 2$ there exists a highly recursive graph $G$ satisfying

$$
\Delta(G)\le 2k-2,\qquad \chi(G)=k,\qquad \chi_r(G)=k+1.
$$

Thus $G$ admits an ordinary $k$-coloring but no computable one with $k$ colors. It does admit a computable coloring with $k+1$ colors.

## Remarks

Gasarch reports Bean's construction and attributes the same bound by different methods to Manaster and Rosenstein. He also records Schmerl's regularization remark: the bounded-degree witness can be replaced by a highly recursive graph in which **every** vertex has degree $2k-2$, with both chromatic numbers unchanged. Regularity is a choice of witness, not a property required of Bean's graph.

## Expansion

The case $k=2$ is [A highly recursive graph of maximum degree two with no recursive 2-coloring](degree-two-graph-without-recursive-two-coloring.md). For $k\ge 3$, [A bounded-degree highly recursive graph with no recursive n-coloring](bounded-degree-graph-without-recursive-coloring.md) gives a highly recursive graph in which every vertex has at most $\lfloor (3k-1)/2\rfloor\le 2k-2$ neighbors, with a proper $k$-coloring and no computable proper $k$-coloring. In that graph the $k$ pairs over a vertex $(z,m,0)$ form a clique by Schmerl's edge rule (1) (p. 827), so its chromatic number is $k$ and $\chi_r\ge k+1$.

The remaining step for $k\ge 3$ is a computable proper coloring with $k+1$ colors of such a witness, keeping every degree at most $2k-2$ and the chromatic number $k$. Schmerl's paper gives no computable $(k+1)$-coloring of its graph, and the uniform bound gives only $2k-1$ colors. Gasarch states the full result for Bean's graph without proof in §5.7.3.

## Depends on

- [Highly recursive graphs](highly-recursive-graphs.md)
- [The recursive chromatic number](recursive-chromatic-number.md)

## Proof depends on

- [A highly recursive graph of maximum degree two with no recursive 2-coloring](degree-two-graph-without-recursive-two-coloring.md)
- [A bounded-degree highly recursive graph with no recursive n-coloring](bounded-degree-graph-without-recursive-coloring.md)

## Sources

- W. Gasarch, [A survey of recursive combinatorics](https://www.cs.umd.edu/~gasarch/papers/rcombsur.pdf), *Handbook of Recursive Mathematics*, vol. 2 (1998), §5.7.3, “Regular Graphs,” second paragraph, p. 49 of the author's copy. The bounded-degree result and regularization remark are unnumbered. The primary works are cited here through the survey: Bean, *Effective coloration* [10]; Manaster and Rosenstein, *Effective matchmaking and k-chromatic graphs* [119]; Schmerl, *Recursive colorings of graphs* [145].
- J. H. Schmerl, [Recursive colorings of graphs](https://doi.org/10.4153/CJM-1980-062-7), *Canadian Journal of Mathematics* 32 (1980), no. 4, 821–830, §2, pp. 823–824, and §3, pp. 826–828: the witnesses used in the expansion above.
- D. Bean, Effective coloration, *Journal of Symbolic Logic* 41 (1976), 469–480 (not read; unverified).
