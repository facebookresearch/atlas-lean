# Separability by two products of regular languages is undecidable

No algorithm decides, given finite automata presenting two binary automatic relations $R,R'$
over a common finite alphabet, whether a union of at most two products of regular languages
contains $R$ and avoids $R'$.

## Depends on

- [Regular relations](regular-relations.md)
- [Separators with a bounded number of products](product-separators.md)
- [Decidability by multi-stack machines](../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Automatic graphs and regular colorings](regular-colorings.md)
- [Regularity of the reachable configurations is undecidable](reachable-regularity.md)
- [From reachable regularity to regular coloring of connected graphs](reachable-regularity-to-coloring.md)
- [Two-product separation from the identity and regular two-coloring](two-products-and-regular-colorings.md)
- [Decidability transfers along mapping reductions](../../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §5, Lemma 5.5 and its proof, p. 11, and §4.2, Theorem 4.4, pp. 8–9 (lower bound for two colors).
