# Shallow clique-minor obstructions are equivalent in the topological form

For graph classes, unbounded clique order at one fixed minor depth is equivalent to unbounded clique order at one fixed topological minor depth.

**Lemma.** Let $\mathcal C$ be any class of simple undirected graphs; its members need not be finite. The following are equivalent:

1. There is an integer $d\ge 0$ such that, for every $m\ge 1$, the clique $K_m$ is a depth-$d$ minor of some graph in $\mathcal C$.
2. There is an integer $e\ge 0$ such that, for every $m\ge 1$, some graph in $\mathcal C$ has a topological depth-$e$ model of $K_m$, with every clique edge represented by a path of length at most $2e+1$.

The bounds $d$ and $e$ are uniform in $m$ but need not be equal. In the finite-host convention of [shallow topological minors](../flip-width-containments/shallow-topological-density.md), condition 2 uses depth $2e$.

## Depends on

- [Nowhere dense graph classes](nowhere-dense-classes.md)
- [Bounded expansion via shallow topological minors](../flip-width-containments/shallow-topological-density.md)

## Proof depends on

- [A topological depth minor is a depth minor](topological-depth-minor-is-depth-minor.md)
- [Unbounded shallow clique minors yield shallow topological clique minors](shallow-clique-minors-give-topological.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, doi:[10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §2, the topological-minor containment preceding Fact 1 and Fact 1's last assertion (manuscript pp. 3–4; published pp. 324–325).
