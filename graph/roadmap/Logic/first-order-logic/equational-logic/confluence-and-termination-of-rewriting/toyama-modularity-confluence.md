# Toyama's modularity of confluence

The disjoint union of two confluent term rewriting systems over disjoint signatures is again confluent, so confluence is a modular property, in contrast with termination, which is not modular.

**Theorem (Toyama, 1987).** Let $\mathcal R_1$ and $\mathcal R_2$ be term rewriting systems over disjoint signatures $F_1$ and $F_2$, and let $\mathcal R_1 \oplus \mathcal R_2$ be their union, a rewriting system over $F_1 \cup F_2$. If $\mathcal R_1$ and $\mathcal R_2$ are both confluent, then $\mathcal R_1 \oplus \mathcal R_2$ is confluent. No left-linearity or termination assumption is required.

## Expansion

Mixed terms are decomposed into layers of alternating signatures; the rank of a term is the number of layers. Toyama's proof shows by induction on rank that the union is confluent, using that rewriting in the topmost layer either preserves its structure or collapses layers, and introducing a normalization of principal subterms via representatives of their equivalence classes chosen consistently by confluence of the components.

Key unstated prerequisites needed before this node is ready for formalization:

- Layers, rank and principal subterms of terms over a disjoint union of signatures
- Collapsing reductions and their interaction with confluence of the component systems

## Depends on

- [The Church–Rosser property is equivalent to confluence](../../term-rewriting/church-rosser-property-and-confluence.md)

## Proof depends on

- [The Church–Rosser property is equivalent to confluence](../../term-rewriting/church-rosser-property-and-confluence.md)

## Sources

- Y. Toyama, "On the Church–Rosser property for the direct sum of term rewriting systems", Journal of the ACM 34(1) (1987), 128–143, [doi:10.1145/7531.7534](https://doi.org/10.1145/7531.7534) (main theorem).
