# A topological depth minor is a depth minor

A topological minor whose representing paths have uniformly bounded length gives a minor model whose branch sets have uniformly bounded radius.

**Lemma.** Let $r \ge 0$, and let $G$ and $H$ be simple undirected graphs. Suppose that $H$ has a topological depth-$r$ model in $G$: the vertices of $H$ are represented by distinct branch vertices of $G$, and every edge of $H$ is represented by a path of length at most $2r+1$ whose interior is disjoint from every other representing path and from all branch vertices. Then $H$ is a depth-$r$ minor of $G$.

Indeed, choose a middle edge of each representing path so that each of the two remaining path segments has length at most $r$, and assign the two segments to the branch sets at their respective ends. The pieces assigned to one branch vertex form a connected set of radius at most $r$; the branch sets are disjoint, and the chosen middle edges join the required pairs.

For finite hosts, topological depth $r$ in this source convention is the same path-length condition as [shallow topological depth $2r$](../flip-width-containments/shallow-topological-density.md), whose parameter $s$ permits paths of length at most $s+1$.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)
- [Bounded expansion via shallow topological minors](../flip-width-containments/shallow-topological-density.md)

## Proof depends on

None.

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, doi:[10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, definitions of $r$-minors and topological $r$-minors and the inclusion $\mathcal C\widetilde\nabla r \subseteq \mathcal C\nabla r$ (manuscript p. 3; published p. 324).
