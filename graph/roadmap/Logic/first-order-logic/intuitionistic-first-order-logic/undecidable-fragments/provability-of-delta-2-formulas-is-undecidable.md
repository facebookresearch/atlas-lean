# Provability of Δ₂ formulas in the Mints hierarchy is undecidable

Consider intuitionistic first-order logic over a relational language, with no function symbols and no equality, restricted to formulas built from atoms with implication and universal quantification, and take the class $\Delta_2 = \Sigma_2 \cap \Pi_2$ of the [Mints hierarchy](mints-hierarchy-of-implicational-universal.md). No algorithm decides whether a given $\Delta_2$ formula is derivable in [natural deduction for intuitionistic first-order logic](../natural-deduction-for-intuitionistic-first-order-logic.md): the predicate on $\mathbb N$ that holds of $n$ exactly when $n$ codes a derivable $\Delta_2$ formula is not [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md). The signature is part of the input; the relation symbols may vary with the formula.

The page assumes that formulas are coded by natural numbers through a coding computable in both directions: the code of a formula is computable from the formula, and from a number one can compute whether it codes a formula and, if it does, the formula.

## Remarks

The source's claims beyond the statement above. Derivability is therefore undecidable for every larger class of the Mints hierarchy, such as $\Sigma_2$, $\Pi_2$ and the higher levels (Section 7, p. 24). Provability of $\Sigma_1$ formulas is Expspace-complete (Theorem 5.9, p. 18). The source outlines, without a full proof, how the undecidability can be adjusted to a suitable fixed finite signature (the remark after Theorem 4.5, p. 13).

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
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Theorem 4.5 and its proof, and the remark after it on the signature (p. 13); Theorem 5.9 (p. 18); Section 7 (p. 24), which also notes that, by conservativity, its hardness results carry over to the first-order language with all connectives; all of arXiv:1610.02675v3. The source fixes no coding of formulas; the coding is an assumption of this page.
