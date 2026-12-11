# Dependent subgraph-closed classes are nowhere dense

Let $\mathcal C$ be a class of simple undirected graphs closed under isomorphism and all subgraphs. If $\mathcal C$ is dependent, then it is nowhere dense.

## Proof

Argue by contraposition. Failure of nowhere density gives a **fixed** $r\ge 0$ for which the exact $r$-subdivisions of arbitrarily large cliques occur as subgraphs of members of $\mathcal C$. For $n\ge 1$, take such a subdivided clique with $n+2^n$ branch vertices, labelled $a_i$ for $0\le i<n$ and $b_J$ for $J\subseteq\{0,\ldots,n-1\}$.

Keep every branch vertex, but keep a subdivided edge only when its ends are $a_i,b_J$ with $i\in J$. Discard all other edges and their subdivision vertices. **Subgraph closure** puts this exact subdivided bipartite incidence graph in $\mathcal C$; its occurrence inside a member alone would not suffice.

Let $\varphi_r(x;y)$ say that a simple path of length $r+1$ joins $x$ to $y$. This is a first-order formula since $r$ is fixed (for $r=0$ it is adjacency). A path starting at a branch vertex must traverse a whole retained chain before it reaches another branch vertex: its internal vertices have degree two. Hence a path of exactly $r+1$ edges from $a_i$ to $b_J$ exists precisely when $i\in J$. The single formula $\varphi_r$ realizes every subset for every $n$. This witnesses the independence property, not merely the order property obtained by keeping only initial segments.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)
- [Monotone classes of coloured digraphs](monotone-classes.md)
- [Stability and dependence for classes of structures](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Nowhere density is equivalent to superflatness](nowhere-dense-iff-superflat.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, Remark 2, and §5, Lemma 8 and the last step of Theorem 9.
