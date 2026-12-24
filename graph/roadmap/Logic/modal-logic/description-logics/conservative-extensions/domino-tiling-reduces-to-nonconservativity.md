# Finite-rectangle domino tiling reduces to ALCQIO non-conservativity

There is a [computable mapping](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) from [bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) $\mathcal D$ to pairs of ALCQIO TBoxes $(\mathcal T_1,\mathcal T_2)$ such that $\mathcal D$ has a solution if and only if $\mathcal T_1 \cup \mathcal T_2$ is not a [deductive conservative extension](deductive-conservative-extensions.md) of $\mathcal T_1$ for $\Gamma = \mathrm{sig}(\mathcal T_1)$. The reduction allows only functionality restrictions $(\leq 1\;r\;\top)$ as number restrictions, in addition to the ordinary ALC constructors, inverse roles, and nominals.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO TBoxes](alcqio-tboxes.md)
- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Deductive conservative extensions in ALCQIO](deductive-conservative-extensions.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on


- [Witness concepts characterize non-conservativity](witness-concepts-characterize-nonconservativity.md)
- [Geometric axioms for the domino encoding](tiling-grid-geometry-axioms.md)
- [The tile axioms enforce unique labels and local matching](tiling-tbox-local-matching.md)
- [Infinite forward paths or unequal square endpoints admit an expansion](tiling-defects-admit-expansion.md)
- [The square-closing concept in the domino reduction](tiling-square-closure-concept.md)

## Expansion

The geometric axioms specify the origin, functionality of the two roles and their inverses, and the four border markers. The local matching lemma gives unique tile labels and matching along existing edges. The link from the border markers to membership in the four prescribed tile sets still needs source-backed axioms and a correctness argument. The construction of a model from a solution must also account for the displayed matching clauses at borders, including when a tile has no allowed successor in a direction.

The expansion lemma shows that a non-expandable model has no infinite forward path and no reachable square with two existing routes to different endpoints. The remaining extraction argument must show that the part reached from the origin is a finite rectangle, including control of partially defined routes, and that its labels give a solution with the prescribed borders.

In the other direction, the square-closing formula is specified. The remaining witness argument must show that a solution yields a model of the first TBox realizing the formula, that every such realization forces the required rectangle with the intended size and border conventions, and that no model of the union can realize it.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §4, Definition 16, the reduction and witness construction, and the remark after Theorem 17, pp. 457–458.
