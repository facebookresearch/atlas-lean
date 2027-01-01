# Provability of monadic Δ₂ formulas is undecidable

No algorithm decides whether a given formula of the class $\Delta_2$ of the [Mints hierarchy](mints-hierarchy-of-implicational-universal.md) whose relation symbols of positive arity are all unary is derivable in [natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md): the predicate on $\mathbb N$ that holds of $n$ exactly when $n$ codes a derivable $\Delta_2$ formula whose relation symbols of positive arity are all unary is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). Nullary relation symbols are also allowed, and the signature is part of the input.

The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Depends on

- [Mints hierarchy of implicational-universal formulas](mints-hierarchy-of-implicational-universal.md)
- [Natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Solvability of deterministic tiling puzzles is undecidable](deterministic-tiling-solvability-is-undecidable.md)
- [The Δ₂ formula of a deterministic tiling puzzle](delta-2-formula-of-a-tiling-puzzle.md)
- [The formula of a deterministic tiling puzzle lies in Δ₂](tiling-puzzle-formula-is-delta-2.md)
- [The formula of a deterministic tiling puzzle is computable from the puzzle](tiling-puzzle-formula-is-computable.md)
- [A provable tiling formula comes from a solvable puzzle](provable-tiling-formula-implies-solvable.md)
- [A solvable tiling puzzle has a provable formula](solvable-tiling-puzzle-gives-a-proof.md)
- [Easy formulas and their monadic translation](monadic-translation-of-easy-formulas.md)
- [The monadic translation preserves provability of easy formulas](monadic-translation-preserves-provability.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Theorem 4.9 and the remark before it (p. 14 of arXiv:1610.02675v3). The source fixes no coding of formulas; the coding is an assumption of this page.
