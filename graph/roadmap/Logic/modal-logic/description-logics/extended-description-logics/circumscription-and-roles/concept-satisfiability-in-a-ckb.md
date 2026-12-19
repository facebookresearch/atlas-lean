# Concept satisfiability with respect to a circumscribed knowledge base

**Definition (Bonatti, Lutz and Wolter, §2.2, Definition 3, p. 726).** Let $K=\mathrm{Circ}_{CP}(\mathcal T,\mathcal A)$ be a circumscribed knowledge base in ALC or ALCI, with circumscription pattern $CP$, TBox $\mathcal T$, and ABox $\mathcal A$. Let $D$ be a concept in the same logic. The concept $D$ is satisfiable with respect to $K$ if there is a model $\mathcal I$ of $K$ for which $D^{\mathcal I}\ne\varnothing$, where $D^{\mathcal I}$ is the set of domain elements satisfying $D$ in $\mathcal I$. By Definition 2, a model of $K$ satisfies both boxes and has no model of those boxes strictly preferred to it under $CP$.

## Depends on

- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [Concept](../../../alc-description-logic/concept.md)
- [ALCI concepts](alci-concepts.md)

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §2.2, Definition 2 (p. 725) and Definition 3, first clause (p. 726).
