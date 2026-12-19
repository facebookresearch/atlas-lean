# Finite validity in well-structured PDL with the fixed-point test is not recursively enumerable

Consider [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md). The page takes the atomic programs to be $a_0, a_1, a_2, \dots$ and the atomic propositions to be $q_0, q_1, q_2, \dots$, indexed by the natural numbers. Each formula has a natural-number code, given by a computable injective map whose set of codes is decidable and whose decoding is computable. Then the set of codes of formulas valid over all finite [PDL models](../propositional-dynamic-logic-pdl/model.md) is not [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Remarks

The source's claims beyond the statement above. The source states the theorem for every variant of PDL in which the Boolean connectives, composition, while loops, the modal operators and $\mathrm{fix}$ can be expressed, and concludes that the formulas of such a variant valid over finite models have no axiomatization (Theorem 4.4, pp. 6–7).

## Proof sketch

The source's proof (p. 7) runs as follows. The set $S$ of formulas that hold at some state of some finite PDL model contains the formula built from every tile set with a periodic tiling of $\mathbb{Z} \times \mathbb{Z}$, and none of the formulas built from tile sets with no tiling of the quadrant. The set $S$ is recursively enumerable. It is not decidable, for otherwise the tile sets whose formula lies in $S$ would form a decidable set that contains the first class of Tiling Fact 2 and is disjoint from the second. By Post's theorem the complement of $S$ is then not recursively enumerable, and neither is the set of formulas valid over finite models, since a formula lies outside $S$ exactly when its negation is valid over finite models.

## Depends on

- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Boxed iteration as a while loop](boxed-iteration-as-a-while-loop.md)
- [Recursively Inseparable](../../../model-theory/undecidable-theories/recursively-inseparable.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Expansion

The proof needs a page for each of these steps:

- Tiling Fact 2 (p. 3): the finite tile sets with a periodic tiling of $\mathbb{Z} \times \mathbb{Z}$ are recursively inseparable from those with no tiling of the quadrant, for tile sets coded by natural numbers, which the source cites as E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Theorem 3.1.7 (not read; unverified);
- the computable map sending each tile set to the conjunction of the grid and tiling conjuncts from the proof of Theorem 4.1, with two properties: if the formula holds at some state of a PDL model, then the tiles tile the quadrant, and if the tiles have a periodic tiling of $\mathbb{Z} \times \mathbb{Z}$, then the formula holds at some state of a finite PDL model (p. 7);
- the recursive enumerability of the set of codes of formulas that hold at some state of some finite PDL model, by a search through finite models (p. 7).

Leads: [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) and [Pointwise periods](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/is-doubly-periodic-iff.md) treat periodic tilings of the plane by Wang tiles.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 3, p. 3 (Tiling Fact 2, the recursive inseparability of the tile sets with a periodic tiling of $\mathbb{Z} \times \mathbb{Z}$ from those with no tiling of the quadrant, which the source cites as E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Theorem 3.1.7 (not read; unverified)), and Section 4, pp. 4 and 6–7 (the atomic propositions and programs of the encoding, Theorem 4.4 and its proof).
