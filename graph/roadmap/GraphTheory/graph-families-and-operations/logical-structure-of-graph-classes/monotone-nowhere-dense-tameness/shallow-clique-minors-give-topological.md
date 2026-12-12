# Unbounded shallow clique minors yield shallow topological clique minors

If clique minors have unbounded order at one fixed depth throughout a graph class, then topological clique minors also have unbounded order at one fixed depth.

**Lemma.** Let $\mathcal C$ be any class of simple undirected graphs; its members need not be finite. Suppose there is an integer $d\ge 0$ such that, for every $m\ge 1$, the clique $K_m$ is a depth-$d$ minor of some graph in $\mathcal C$. Then there is an integer $e\ge 0$, independent of $m$, such that, for every $m\ge 1$, some graph in $\mathcal C$ contains a topological depth-$e$ model of $K_m$: its edges are represented by pairwise internally vertex-disjoint paths of length at most $2e+1$, and no path interior contains a branch vertex.

The conclusion is uniform in the clique order: the same $e$ works for every $m$. For finite hosts, the conclusion says that the cliques have unbounded order among the [shallow topological minors at depth $2e$](../flip-width-containments/shallow-topological-density.md).

**Derived here (extension to infinite hosts).** A depth-$d$ model of a finite clique in an infinite host can be trimmed to a finite subgraph: choose one joining edge for every clique edge and, inside each branch set, choose paths of length at most $d$ from its center to the finitely many chosen endpoints. Apply Nešetřil and Ossona de Mendez's finite-graph Lemma 2.3 to this finite subgraph. The resulting topological model remains in the original host, and its depth bound depends only on $d$, not on the clique order.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)

## Proof depends on

None.

## Sources

- J. Nešetřil and P. Ossona de Mendez, “On nowhere dense graphs”, *European Journal of Combinatorics* 32(4) (2011), 600–617, doi:[10.1016/j.ejc.2011.01.006](https://doi.org/10.1016/j.ejc.2011.01.006). [Manuscript copy](https://www.academia.edu/2991823/On_Nowhere_Dense_Graphs), §2.3, Lemma 2.3 and its proof (manuscript pp. 6–7).
- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, doi:[10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, Fact 1, last assertion (manuscript p. 4), which cites the preceding paper.
