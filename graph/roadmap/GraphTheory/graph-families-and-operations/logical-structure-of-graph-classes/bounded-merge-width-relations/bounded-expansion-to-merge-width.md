# Bounded expansion implies bounded merge-width

Every class of nonempty finite simple graphs of bounded expansion has bounded merge-width. The quantitative bound uses a weak coloring number at **one larger radius**: for every nonempty graph $G$ and finite radius $r$,

$$
\mathrm{wcol}_{r+1}(G) \le k \quad\Longrightarrow\quad \mathrm{mw}_r(G) \le 3\cdot 2^k.
$$

In a total order of $V(G)$, a vertex $u$ is weakly $s$-reachable from $v$ if a path of length at most $s$ from $v$ to $u$ has $u$ as its least vertex. The path of length zero counts. The weak coloring number $\mathrm{wcol}_s(G)$ is the minimum, over all such orders, of the maximum number of weakly $s$-reachable vertices from any one vertex. Zhu's characterization gives a uniform bound on this number at each fixed radius for a class of bounded expansion. Applying it at $s=r+1$ proves the class implication from the displayed estimate.

## Proof of the estimate

Choose an order witnessing $\mathrm{wcol}_{r+1}(G)\le k$. Starting with the largest vertex, grow a final segment $L$ one vertex at a time; write $S=V(G)\setminus L$. Keep the vertices of $S$ in singleton parts and group the vertices of $L$ by their neighborhoods in $S$. Resolve exactly the edges with both ends in $L$. The partitions coarsen from singletons to one part, and resolved pairs only accumulate. Unresolved pairs between parts in $L$ are nonedges; adjacency to any singleton in $S$ is constant on each part. These are the merge sequence conditions.

A radius-$r$ ball in the resolved graph centered in $S$ is a singleton. For a center $v$ in $L$, every reached vertex $w$ lies in $L$. Each neighbor $u$ of $w$ in $S$ is weakly $(r+1)$-reachable from $v$: append $wu$ to the path in $L$, whose vertices are all larger than $u$. Thus the neighborhoods in $S$ of all reached vertices are subsets of one set of size at most $k$. The ball meets at most $2^k$ current parts. When one vertex $x$ moves from $S$ to $L$, a new neighborhood class separates into at most three parts of the preceding partition: $x$ itself, if present, and two groups of earlier members of $L$, according to whether they are adjacent to $x$. Counting the preceding partition against the current resolved pairs therefore costs at most a factor of three.

## Depends on

- [Bounded expansion](../bounded-flip-width-contains-bounded-expansion-and-twin-width.md)
- [Radius-$r$ merge-width](../merge-width.md)

## Proof depends on

- [Merge sequences and the preceding-partition width convention](../merge-width.md)

## Expansion

State Zhu's characterization used above: a graph class has bounded expansion if and only if its weak $s$-coloring numbers are uniformly bounded for every finite $s$ (Lemma 7.4). The neighborhood argument proves the estimate but not this link to bounded expansion.

## Sources

- Jan Dreier and Szymon Toruńczyk, [“Merge-width and First-Order Model Checking,” STOC 2025](https://doi.org/10.1145/3717823.3718259), pp. 1944–1955. [Full version, arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Theorem 1.6 and Section 7.2, Lemmas 7.4 (Zhu's characterization) and 7.5 (the estimate), pp. 37–38.
