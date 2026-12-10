# Non-instance checking reduces to concept satisfiability in a cKB

Let $\mathrm{Circ}_{CP}(\mathcal T,\mathcal A)$ be an ALC or ALCI cKB, let $C$ be a concept in the same logic, and let $a$ be an individual name. Choose a fresh concept name $X$ and let $CP'$ add $X$ to the minimized names of $CP$, leaving the preference relation unchanged. Then $a$ is an instance of $C$ with respect to the original cKB if and only if $X\sqcap\neg C$ is **not** satisfiable with respect to $\mathrm{Circ}_{CP'}(\mathcal T,\mathcal A\cup\{X(a)\})$. Here $X$ is fresh for the pattern, both boxes and the query. The transformation changes neither the TBox nor the status of any role name.

## Depends on

- [Circumscribed description logic knowledge bases](../circumscribed-description-logic-knowledge-bases.md)
- [Concept](../../../alc-description-logic/concept.md)
- [ALCI concepts](alci-concepts.md)
- [TBox](../../../alc-description-logic/tbox.md)
- [ABox](../../../alc-description-logic/abox.md)

## Proof depends on

None.

## Expansion

The source states the equivalence without a separate proof. Record the projection and extension of preferred models when a fresh minimized concept name is added with a single ABox assertion.

## Sources

- P. A. Bonatti, C. Lutz and F. Wolter, [*The Complexity of Circumscription in Description Logic*](https://jair.org/index.php/jair/article/download/10620/25399), *Journal of Artificial Intelligence Research* 35 (2009), 717–773, doi:10.1613/jair.2763, §2.2, p. 726, the second reduction after Definition 3.
