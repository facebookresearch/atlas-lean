# The Adler–Adler equivalence for monotone graph classes

For a class of simple undirected graphs closed under isomorphism and all subgraphs (not only induced subgraphs), the following are equivalent: the class is nowhere dense; it is stable; it is dependent. Stability and dependence concern all first-order formulas in the graph language, not just adjacency.

More generally, let $\mathcal C$ be a monotone class over a fixed finite relational signature of arity at most two. Write $\overline{\mathcal C}$ for its class of underlying undirected graphs. The six equivalent conditions are: $\overline{\mathcal C}$ is nowhere dense; $\overline{\mathcal C}$ is superflat; $\mathcal C$ is stable; $\overline{\mathcal C}$ is stable; $\mathcal C$ is dependent; $\overline{\mathcal C}$ is dependent.

## Proof

For graphs, follow the cycle: nowhere density implies stability, stability implies dependence, and dependence implies nowhere density by subgraph closure. Following the cycle from any one condition gives both of the others.

For coloured digraphs, nowhere density of the underlying graphs is equivalent to superflatness. It gives stability of both classes by the forward implication, hence dependence of both. Conversely, replace each underlying-graph atom $E(x,y)$ by $x\ne y \wedge \bigvee_R (R(x,y)\vee R(y,x))$, where $R$ ranges over the binary relation symbols of the finite signature. The empty disjunction is false, and the inequality excludes loops even when $R(x,x)$ holds. This substitution translates every independence pattern in $\overline{\mathcal C}$ into one in $\mathcal C$. Thus dependence of $\mathcal C$ implies dependence of $\overline{\mathcal C}$.

Finally $\overline{\mathcal C}$ is subgraph-closed: to realize a subgraph, restrict to its vertices and erase the binary tuples on pairs whose edges were deleted. The resulting structure injects homomorphically into the original, so monotonicity puts it in $\mathcal C$. The reverse implication for graphs now gives nowhere density of $\overline{\mathcal C}$.

## Remarks

Closure under arbitrary subgraphs is essential: the class of all complete graphs is stable but contains cliques of every finite order already at depth zero. Adler and Adler give two further examples immediately after Theorem 9. Without subgraph closure, linear orders can be coded in a dependent but unstable class of graphs. The relational-signature hypothesis matters too: linear orders represented by the single binary function $\min$ form a dependent but unstable class, with $x\le y$ definable by $\min(x,y)=x$.

## Depends on

- [Monotone classes of coloured digraphs](monotone-classes.md)
- [Nowhere dense graph classes](nowhere-dense-classes.md)
- [Superflat graph classes](superflat-classes.md)
- [Stability and dependence for classes of structures](../monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Nowhere dense classes are stable](nowhere-dense-implies-stable.md)
- [Stable classes are dependent](stable-implies-dependent.md)
- [Dependent subgraph-closed classes are nowhere dense](dependent-monotone-implies-nowhere-dense.md)
- [Nowhere density is equivalent to superflatness](nowhere-dense-iff-superflat.md)

## Sources

- H. Adler and I. Adler, “Interpreting nowhere dense graph classes as a classical notion of model theory”, *European Journal of Combinatorics* 36 (2014), 322–330, [doi:10.1016/j.ejc.2013.06.048](https://doi.org/10.1016/j.ejc.2013.06.048). [Accepted manuscript](https://eprints.whiterose.ac.uk/101104/1/Interpretations.pdf), §5, Theorem 9, its proof and the examples following it.
