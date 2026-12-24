# The mapping space axiom for a topological model category

Write $\mathcal C(U,V)$ for the space of maps from $U$ to $V$ in a
space-enriched model category $\mathcal C$. In EKMM's terminology the
model category is **topological** if it is topologically complete and
cocomplete and satisfies the following condition. Given a model
cofibration $i:A\to B$ and a model fibration $p:X\to Y$, the map

$$
\mathcal C(B,X)\longrightarrow
\mathcal C(A,X)\times_{\mathcal C(A,Y)}\mathcal C(B,Y),
\qquad h\longmapsto(h\circ i,p\circ h)
$$

must be a Serre fibration of spaces. It must also be a weak equivalence
if $i$ or $p$ is a weak equivalence. The pullback uses postcomposition
with $p$ and precomposition with $i$. The model cofibrations and
fibrations here are the ones EKMM calls $q$-cofibrations and $q$-fibrations.

## Depends on

- [Lifting and factorization for three map classes](../model-category-structures/lifting-and-factorization-for-three-map-classes.md)
- [Enriched categories and full functor mapping objects](../../../../CategoryTheory/enriched-categories/development-route/enriched-functor-mapping.md)
- [Serre fibrations](../../../algebraic-topology/homotopy-theory/serre-fibration.md)
- [Weak preservation, replacement choices and accessibility](../functorial-replacements.md)

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=154),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  VII, Definition 4.2 and (4.3), p. 141.
