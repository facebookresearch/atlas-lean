# Resolution length for perfect matching on explicit highly unbalanced bipartite graphs

Fix constants $0<\kappa<\tfrac32-\sqrt 2$ and $\varepsilon>0$. There is an explicitly constructible family of bipartite graphs $G$ with $n$ right vertices, $m=2^{\Theta(n^\kappa)}$ left vertices, and maximum left degree $O((\log m)^{1/\sqrt\kappa})$, for which every resolution refutation of the perfect matching formula has length at least

$$
\exp\!\left(\Omega\!\left(n^{1-2\sqrt\kappa(2-\sqrt\kappa)-\varepsilon}\right)\right).
$$

The asymptotic bounds are for growing $n$ with $\kappa$ and $\varepsilon$ fixed. In $\mathrm{PM}(G)$ one Boolean variable is assigned to each edge; at each vertex on either side the clauses say that at least one incident edge is selected and no two are selected. Refutation length counts clause lines. There is no random sampling or probability qualifier on this family.

For $\kappa=1/16$ the degree bound becomes $O((\log m)^4)$ and the exponent of $n$ in the length bound becomes $1/8-\varepsilon$.

## Depends on

- [Resolution refutation](../../../../propositional-logic/resolution-size-and-width/is-resolution-refutation.md)

## Proof depends on

None.

## Sources

- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, CCC 2020, [doi:10.4230/LIPIcs.CCC.2020.28](https://doi.org/10.4230/LIPIcs.CCC.2020.28). Corollary 27, §5.1, p. 28:21 (explicit construction and parameter bounds); clauses (1a)–(1d), p. 28:2; §2 for length.
- S. F. de Rezende, J. Nordström, K. Risse and D. Sokolov, *Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas over Sparse Graphs*, TheoretiCS 4 (2025), Article 9, [doi:10.46298/theoretics.25.9](https://doi.org/10.46298/theoretics.25.9) (journal version). Corollary 5.7, p. 30, whose graphs come from Corollary 2.4, p. 12; the proof of Corollary 2.4 takes $m = 2^{\varepsilon' n^\kappa}$ for a small constant $\varepsilon' > 0$.
