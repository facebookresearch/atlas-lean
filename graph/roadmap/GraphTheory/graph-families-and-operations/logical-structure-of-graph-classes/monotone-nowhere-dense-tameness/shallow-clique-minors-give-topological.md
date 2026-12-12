# Unbounded shallow clique minors yield shallow topological clique minors

If clique minors have unbounded order at one fixed depth throughout a graph class, then topological clique minors also have unbounded order at one fixed depth.

**Lemma.** Let $\mathcal C$ be any class of simple undirected graphs; its members need not be finite. Suppose there is an integer $d\ge 0$ such that, for every $m\ge 1$, the clique $K_m$ is a depth-$d$ minor of some graph in $\mathcal C$. Then there is an integer $e\ge 0$, independent of $m$, such that, for every $m\ge 1$, some graph in $\mathcal C$ contains a topological depth-$e$ model of $K_m$: its edges are represented by pairwise internally vertex-disjoint paths of length at most $2e+1$, and no path interior contains a branch vertex.

The conclusion is uniform in the clique order: the same $e$ works for every $m$. For finite hosts, the conclusion says that the cliques have unbounded order among the [shallow topological minors at depth $2e$](../flip-width-containments/shallow-topological-density.md).

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)
- [Bounded expansion via shallow topological minors](../flip-width-containments/shallow-topological-density.md)

## Proof depends on

None.

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, doi:[10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, Fact 1, last assertion, attributed there to Nešetřil and Ossona de Mendez (manuscript p. 4; published p. 325).
