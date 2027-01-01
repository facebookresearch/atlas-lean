# Translational monotiling of periodic regions of virtually ℤ² spaces is undecidable

No algorithm decides, given a finite abelian group $G_0$, a set $E \subseteq G_0$ and a finite set
$F \subseteq \mathbb{Z}^2 \times G_0$, whether the single tile $F$ tiles $\mathbb{Z}^2 \times E$ by translations.

**Theorem (Greenfeld and Tao).** No algorithm can, for every input consisting of

- a finite [abelian group](../../../../GroupTheory/group-basics/abelian-group.md) $G_0$, given as a product of cyclic groups,
- a set $E \subseteq G_0$,
- a finite set $F \subseteq \mathbb{Z}^2 \times G_0$,

decide in finite time whether $F$ tiles $\mathbb{Z}^2 \times E$, that is, whether some $A \subseteq \mathbb{Z}^2 \times G_0$
satisfies $A \oplus F = \mathbb{Z}^2 \times E$ in the sense of
[translational tilings](translational-tilings-by-finitely-many-tiles.md).

Here an algorithm is a [multi-stack machine deciding a predicate](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md), for the coding of these inputs as finite data fixed on the page on translational tilings. The group $G_0$ is part of the input, not fixed.

## Depends on

- [Translational tilings by finitely many tiles](translational-tilings-by-finitely-many-tiles.md)
- [Abelian group](../../../../GroupTheory/group-basics/abelian-group.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Quadrant tiling is undecidable](../quadrant-tiling/quadrant-tiling-is-undecidable.md)
- [Quadrant tiling problems reduce to Sudoku puzzles](encoding-quadrant-tiling-problems-as-sudoku-puzzles.md)
- [Sudoku puzzles can be encoded as monotiling problems](encoding-sudoku-puzzles-as-monotiling-problems.md)
- [Mapping reductions are computed by multi-stack machines](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Many-one reducibility is transitive](../../../degrees-and-hierarchies/many-one-reducible-trans.md)
- [Decidability transfers along mapping reductions](../../../computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Remarks

The source's claims beyond the statement above. The problem is even Turing complete, of [Turing degree](../../../degrees-and-hierarchies/turing-degrees-and-the-turing-jump/turing-degree-of.md) $0'$ (Remark 1.4, p. 5). The source asks whether some fixed finite abelian group $G_0$ already makes the problem undecidable (Question 7.1, p. 42), and considers it plausible that one may always choose $E = G_0$ (Remark 6.2, p. 35). In $\mathbb{Z}^2$ itself translational monotiling is decidable, as the source recalls from work of Bhattacharya and of Wang (p. 4).

## Sources

- R. Greenfeld and T. Tao, "Undecidability of translational monotilings", *Journal of the European Mathematical Society*, published online 2025, doi:[10.4171/JEMS/1673](https://doi.org/10.4171/JEMS/1673) (not read; unverified); read in arXiv:2309.09504v2: Theorem 1.3 (p. 5), with Corollary 2.7 (p. 10) and Theorems 3.2 and 3.3 (p. 12); Remark 1.4 (p. 5), the discussion of $\mathbb{Z}^2$ (p. 4), Remark 6.2 (p. 35) and Question 7.1 (p. 42), in the numbering of that version.
