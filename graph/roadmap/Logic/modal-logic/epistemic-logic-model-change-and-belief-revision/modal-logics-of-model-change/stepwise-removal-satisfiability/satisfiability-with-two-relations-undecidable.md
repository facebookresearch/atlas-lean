# Satisfiability of stepwise removal logic with two accessibility relations is undecidable

No algorithm decides, given a formula of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md) with the two relation indices $u$ and $r$, whether it is true at some point of some relational model $(W, R_u, R_r, V)$: the set of satisfiable formulas of this language is undecidable.

The page assumes that the proposition letters are $p_0, p_1, \dots$, one for each natural number, and that formulas are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula is computable from the codes of its parts; and from a number one can compute whether it codes a formula, which of $\bot$, $\neg$, $\vee$, $\Diamond_u$, $\Diamond_r$ and $\langle - \cdot \rangle \cdot$ forms it, or which letter it is, and the codes of its parts. A set of formulas is *decidable* when the set of their codes is [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source's claims beyond the statement above. The source remarks that standard techniques, for which it cites Kracht and Wolter (1999), reduce the two standard modalities of its proof to one, and that it omits the details because the formulas would be costly to write out (Section 5.2, p. 24). It adds that the argument also works for languages less expressive than $\mathsf{MLSR}$: an extra standard modality that surveys the domain by the spypoint technique of hybrid logic can take the place of the universal modality (p. 24). The source gives neither construction. It does not fix the set of proposition letters or a coding of formulas; the page adds both.

## Depends on

- [Modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md)
- [Formula](../formula-2.md)
- [Relational models with indexed accessibility relations](../rel-model.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The stepwise removal tiling formula is satisfiable exactly when its tiles tile the quadrant](tiling-formula-satisfiable-iff-quadrant-tiling.md)
- [Quadrant tiling is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Computing stepwise removal tiling formulas from quadrant instances](tiling-formula-is-computable.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), whose numbering and page numbers are used here: Section 2, Definition 2.1, p. 4, and Section 5.2, Theorem 5.3, its proof and the remarks after it, pp. 23–24.
