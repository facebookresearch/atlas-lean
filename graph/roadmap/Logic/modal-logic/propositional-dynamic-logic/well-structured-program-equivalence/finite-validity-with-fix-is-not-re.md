# Finite validity in well-structured PDL with the fixed-point test is not recursively enumerable

Consider [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md). The page assumes that the sets of atomic programs and atomic propositions are countably infinite. Then the set of formulas valid over all finite [PDL models](../propositional-dynamic-logic-pdl/model.md) is not [recursively enumerable](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md).

## Remarks

The source's claims beyond the statement above. The source states the theorem for every variant of PDL in which the Boolean connectives, composition, while loops, the modal operators and $\mathrm{fix}$ can be expressed, and concludes that the formulas of such a variant valid over finite models have no axiomatization (Theorem 4.4, pp. 6–7).

## Depends on

- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Recognizability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable.md)

## Proof depends on

- [Boxed iteration as a while loop](boxed-iteration-as-a-while-loop.md)
- [Recursively Inseparable](../../../model-theory/undecidable-theories/recursively-inseparable.md)
- [Decidability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)
- [Recognizability transfers along mapping reductions](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/tm2-recognizable-of-many-one-reducible.md)
- [Post's theorem for multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable-iff-tm2-recognizable-and-t.md)

## Expansion

The source's proof (p. 7) also uses results that no page states:

- Tiling Fact 2 (p. 3): the finite tile sets with a periodic tiling of $\mathbb{Z} \times \mathbb{Z}$ are recursively inseparable from those with no tiling of the quadrant, which the source cites as E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Theorem 3.1.7 (not read; unverified);
- for each tile set, the conjunction of the grid and tiling conjuncts from the proof of Theorem 4.1 is satisfiable only if the tiles tile the quadrant, and is satisfiable in a finite model when they have a periodic tiling of $\mathbb{Z} \times \mathbb{Z}$ (p. 7);
- the formulas satisfiable in some finite model form a recursively enumerable set, by a search through finite models (p. 7).

Leads: [Wang tiles and valid tilings](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/wang-tiles-and-valid-tilings.md) and [Pointwise periods](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/is-doubly-periodic-iff.md) treat periodic tilings of the plane by Wang tiles.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 3, p. 3 (Tiling Fact 2, the recursive inseparability of the tile sets with a periodic tiling of $\mathbb{Z} \times \mathbb{Z}$ from those with no tiling of the quadrant, which the source cites as E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997, Theorem 3.1.7 (not read; unverified)), and Section 4, pp. 4 and 6–7 (the atomic propositions and programs of the encoding, Theorem 4.4 and its proof).
