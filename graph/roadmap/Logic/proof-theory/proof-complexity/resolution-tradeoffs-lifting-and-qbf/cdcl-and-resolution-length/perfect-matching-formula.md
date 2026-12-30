# Perfect matching formula of a bipartite graph

Let $G$ be a finite bipartite graph with left vertex set $L$, right vertex set $R$ and edge set $E$, without multiple edges. The *perfect matching formula* $\mathrm{PM}(G)$ is the CNF formula with one Boolean variable $x_e$ for each edge $e\in E$ and the following clauses:

1. for every vertex $v\in L\cup R$, the clause $\bigvee_{e\ni v}x_e$ over the edges incident to $v$;
2. for every vertex $v\in L\cup R$ and every pair of distinct edges $e\neq e'$ incident to $v$, the clause $\neg x_e\vee\neg x_{e'}$.

So the clauses are required at the left and at the right vertices alike. An assignment satisfies $\mathrm{PM}(G)$ exactly when the edges $e$ with $x_e$ true form a perfect matching of $G$: every vertex lies on exactly one of them. In particular $\mathrm{PM}(G)$ is unsatisfiable when $|L|\ne|R|$, and it contains the empty clause when some vertex has no incident edge. If $L$ and $R$ are both empty, there are no variables and no clauses, the empty conjunction is true, and the empty assignment, whose selected edges form the empty matching, is the only satisfying assignment.

## Depends on

- [CNF formula](../../../../propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/cnf.md)
- [Neighbourhoods](neighbourhoods.md): each left vertex specifies its set of right neighbours.
- [Edge variables](edge-variable.md): restrict the pair encoding to edges of $G$.
- [Functional pigeonhole CNF](functional-pigeonhole-cnf.md): left existence (1.1a) and exclusion at right and left vertices (1.1b) and (1.1c); right existence (1.1d) completes the formula.
- [Labelled perfect matching](../../../../../GraphTheory/matchings-and-flows/matching-polytope/is-labelled-perfect-matching.md): use the two endpoints of each edge in $E$.

## Proof depends on

- [Satisfaction of a CNF formula](../../../../propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/satisfies-3.md): all clauses must hold.
- [Satisfaction of a clause](../../../../propositional-logic/normal-forms-and-cnf-transformations/conjunctive-normal-form/satisfies-2.md): only values on edge variables matter.
- [Perfect matching by incident edge counts](../../../../../GraphTheory/matchings-and-flows/matching-polytope/is-labelled-perfect-matching-iff-card-in.md): the graph has no loops.

## Related topics

- [Resolution length for perfect matching on random unbalanced bipartite graphs](random-perfect-matching-log-squared-degree.md)
- [Resolution length for perfect matching on explicit highly unbalanced bipartite graphs](explicit-perfect-matching-resolution-length.md)

## Sources

- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, *TheoretiCS* 4 (2025), Article 9, [doi:10.46298/theoretics.25.9](https://doi.org/10.46298/theoretics.25.9), clauses (1.1a)–(1.1d), p. 2.
