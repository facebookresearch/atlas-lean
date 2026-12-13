# Satisfiability of stepwise removal logic with two accessibility relations is undecidable

No algorithm decides, given a formula of the [modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md) with the two relation indices $u$ and $r$, whether it is true at some point of some relational model $(W, R_u, R_r, V)$: the set of satisfiable formulas of this language is undecidable.

The page assumes that the proposition letters are $p_0, p_1, \dots$, one for each natural number, and that formulas are coded by natural numbers through a Gödel numbering that is computable in both directions: the code of $p_i$ is computable from $i$; the code of a formula is computable from the codes of its parts; and from a number one can compute whether it codes a formula, which of $\bot$, $\neg$, $\vee$, $\Diamond_u$, $\Diamond_r$ and $\langle - \cdot \rangle \cdot$ forms it, or which letter it is, and the codes of its parts. A set of formulas is *decidable* when the set of their codes is [decidable by a multi-stack machine](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), and *undecidable* otherwise.

## Remarks

The source states: "**Theorem 5.3.** *The satisfiability problem for $\mathsf{MLSR}$ with two binary accessibility relations $R_u$ and $R_r$ is undecidable.*" (Section 5.2, p. 23). It does not fix the set of proposition letters or a coding of formulas; the page adds both.

The source's claims beyond the statement above. "The two standard modalities used in this proof can be reduced to one using standard techniques [Kracht and Wolter, 1999], but we forego details here because of the syntactic cost involved in writing the formulas." (p. 24), and "But it will also work with languages that are less expressive than $\mathsf{MLSR}$. In particular, one can replace the universal modality by an extra standard modality that can survey the domain by employing the well-known 'spypoint technique' from hybrid logic." (p. 24). The source gives neither construction.

## Depends on

- [Modal logic of stepwise removal](../modal-logic-of-stepwise-removal.md)
- [Formula](../formula-2.md)
- [Relational models with indexed accessibility relations](../rel-model.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The stepwise removal tiling formula is satisfiable exactly when its tiles tile the quadrant](tiling-formula-satisfiable-iff-quadrant-tiling.md)
- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Restriction of a plane tiling](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Compactness criterion for Wang tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Expansion

The source reduces to satisfiability, through [the satisfiability of the tiling formula](tiling-formula-satisfiable-iff-quadrant-tiling.md), the problem whether a finite set of Wang tiles tiles $\mathbb N \times \mathbb N$, and refers readers to Blackburn, de Rijke and Venema and to Marx "for details" (p. 23). Two steps have no page:

- The undecidability of that quadrant problem for Wang tiles. The linked [plane tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md) gives it once a page states that a finite set of Wang tiles tiles $\mathbb N \times \mathbb N$ if and only if it tiles $\mathbb Z \times \mathbb Z$, as E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Proposition 3.1.3 (p. 89), state for domino systems; the [restriction](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md) and [compactness](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md) pages give the two directions only for regions of $\mathbb Z \times \mathbb Z$, without the passage from a tiling of the quadrant to tilings of centered squares. The page [Quadrant tiling is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-is-undecidable.md) states undecidability for arbitrary horizontal and vertical matching relations, which give the Wang case only through a computable conversion of such relations into colors.
- The computability of the map from finite sets of Wang tiles, with colors coded by natural numbers, to the codes of their tiling formulas, with the letter $t_i$ taken as $p_i$, which the source leaves implicit.

## Sources

- J. van Benthem, K. Mierzewski and F. Zaffora Blando, "The modal logic of stepwise removal", *The Review of Symbolic Logic* 15(1):36–63, 2022, doi:10.1017/S1755020320000258; read as [arXiv:2103.05117v1](https://arxiv.org/abs/2103.05117v1), whose numbering and page numbers are used here: Section 2, Definition 2.1, p. 4, and Section 5.2, Theorem 5.3, its proof and the remarks after it, pp. 23–24.
