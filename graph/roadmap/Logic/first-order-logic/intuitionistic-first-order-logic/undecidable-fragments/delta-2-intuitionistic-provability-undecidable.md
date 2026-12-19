# Intuitionistic provability of Δ₂ formulas in the Mints hierarchy is undecidable

Provability in intuitionistic first-order logic is undecidable already for formulas built from implication and universal quantification at the level $\Delta_2$ of the Mints hierarchy, and even when predicates of positive arity are all unary.

**Theorem (Schubert, Urzyczyn and Zdanowski).** Consider intuitionistic first-order logic without function symbols and equality, restricted to the $(\forall,\to)$-fragment, and the class $\Delta_2 = \Sigma_2 \cap \Pi_2$ of the [Mints hierarchy](mints-hierarchy-of-implicational-universal.md).

1. It is undecidable whether a given $\Delta_2$ formula is provable (Theorem 4.5).
2. This remains undecidable for $\Delta_2$ formulas whose predicate symbols of positive arity are all unary (Theorem 4.9); the formulas of the proof also contain nullary atoms (such as $\mathit{start}$ and $\mathit{loop}$, and those that the translation of Section 4.1 introduces for binary predicates).

The reductions here allow predicate symbols to vary with the input. Clause 2 uses unary and nullary symbols only.

## Depends on

- [Mints hierarchy of implicational-universal formulas](mints-hierarchy-of-implicational-universal.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [Solvability of deterministic tiling puzzles is undecidable](solvability-of-deterministic-tiling-puzzles-is-undecidable.md)
- [Deterministic tiling puzzles reduce to intuitionistic provability of Δ₂ formulas](tiling-puzzles-reduce-to-delta-2-provability.md)
- [Eliminating binary predicates from easy formulas preserves intuitionistic provability](eliminating-binary-predicates-from-easy-formulas.md)

## Proof depends on

- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Proof sketch

Solvability of deterministic tiling puzzles is undecidable and reduces effectively to provability of the $\Delta_2$ formulas $\Phi_G$, which gives clause 1 (Theorem 4.5). The formulas of $\Gamma_G$ are easy, so the binary-to-unary-and-nullary translation reflects provability as well as preserving it. It adds no quantifiers and preserves the signs of existing quantifiers, giving clause 2 (Theorem 4.9).

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Theorems 4.5 and 4.9, Lemma 3.1 and Sections 3 and 4 of arXiv:1610.02675v3.
