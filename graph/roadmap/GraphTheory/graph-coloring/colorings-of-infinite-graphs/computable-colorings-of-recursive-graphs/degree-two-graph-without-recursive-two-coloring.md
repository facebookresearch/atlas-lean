# A highly recursive graph of maximum degree two with no recursive 2-coloring

There is a highly recursive graph $G$ in which every vertex has at most two neighbors and

$$
\chi(G)=2,\qquad \chi_r(G)=3.
$$

So $G$ has a proper coloring with two colors, but no computable proper coloring of $G$ uses only two colors. A computable proper coloring with three colors exists.

## Proof sketch

Fix two disjoint recursively enumerable sets $X,Y\subseteq\mathbb{N}$ that are recursively inseparable, and a computable one-to-one enumeration $z_0,z_1,z_2,\ldots$ of $X\cup Y$ in which $z_i\in X$ exactly when $i$ is even. Triples of natural numbers are coded computably as natural numbers.

The vertices are the triples $(z,m,k)$ with $k\in\{0,1\}$ and $z\notin\{z_0,\ldots,z_{m-1}\}$, together with the triples $(z_m,m,2)$ for even $m$. The edges join $(z,m,k)$ to $(z,m+1,k)$ for $k\in\{0,1\}$ whenever both are vertices, join $(z_m,m,0)$ and $(z_m,m,1)$ to $(z_m,m,2)$ for even $m$, and join $(z_m,m,0)$ to $(z_m,m,1)$ for odd $m$. For each $z$, the vertices $(z,m,0)$ and $(z,m,1)$ form two paths in $m$. If $z=z_m$, both paths stop at $m$ and are joined there: through the extra vertex $(z_m,m,2)$ when $m$ is even, directly when $m$ is odd. The neighbors of a vertex can be read off these rules, so $G$ is highly recursive, and no vertex has more than two neighbors.

Every connected component is a finite path or a one-way infinite path, so $G$ has a proper 2-coloring, and $G$ has edges. In any proper 2-coloring, $(z,0,0)$ and $(z,0,1)$ get the same color when $z\in X$ (they are joined by a path with $2m+2$ edges, where $z=z_m$) and different colors when $z\in Y$ (a path with $2m+1$ edges). A computable proper 2-coloring $c$ would make $\{z : c((z,0,0))=c((z,0,1))\}$ a recursive set containing $X$ and disjoint from $Y$, which is impossible. Hence $\chi_r(G)\ge 3$, and the uniform bound with $k=2$ gives $\chi_r(G)\le 3$.

## Depends on

- [Highly recursive graphs](highly-recursive-graphs.md)
- [The recursive chromatic number](recursive-chromatic-number.md)

## Proof depends on

- [Recursively inseparable sets](../../../../Logic/model-theory/undecidable-theories/recursively-inseparable.md)
- [Recursively inseparable recursively enumerable sets exist](../../../../TheoryOfComputation/degrees-and-hierarchies/productive-creative-simple-and-immune-sets/recursively-inseparable-re-sets-exist.md)
- [A uniform color bound for highly recursive graphs](uniform-recursive-color-bound.md)

## Sources

- J. H. Schmerl, [Recursive colorings of graphs](https://doi.org/10.4153/CJM-1980-062-7), *Canadian Journal of Mathematics* 32 (1980), no. 4, 821–830: the graph, its 2-coloring and the absence of a recursive 2-coloring are the proof of Theorem 2 for $n=2$ at the start of §2, pp. 823–824; the recursive 3-coloring is Theorem 1 for $n=2$, p. 821, proved in §1. The degree bound weakens Schmerl's description of this graph as 2-regular (§3, p. 827): a vertex $(z,0,k)$ with $z\ne z_0$ has only one neighbor.
