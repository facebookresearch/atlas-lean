# Finite-rectangle domino tiling reduces to ALCQIO non-conservativity

There is a [computable mapping](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md) from [bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md) $\mathcal D$ to pairs of ALCQIO TBoxes $(\mathcal T_1,\mathcal T_2)$ such that $\mathcal D$ has a solution if and only if $\mathcal T_1 \cup \mathcal T_2$ is not a [deductive conservative extension](deductive-conservative-extensions.md) of $\mathcal T_1$ for $\Gamma = \mathrm{sig}(\mathcal T_1)$. The reduction allows only functionality restrictions $(\leq 1\;r\;\top)$ as number restrictions, in addition to the ordinary ALC constructors, inverse roles, and nominals.

## Depends on

- [ALCQIO concepts](alcqio-concepts.md)
- [ALCQIO TBoxes](alcqio-tboxes.md)
- [Bordered domino systems](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/translational-tiling-problems/bordered-domino-system.md)
- [Deductive conservative extensions in ALCQIO](deductive-conservative-extensions.md)
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)

## Proof depends on

- [Witness concepts characterize non-conservativity](witness-concepts-characterize-nonconservativity.md)

## Expansion

Lutz, Walther and Wolter use a nominal for the origin, functional horizontal and vertical roles and their inverses, and concept names for the tiles and the four borders. Their second TBox uses fresh concept names to permit a model expansion when an infinite path starts at the origin or there is a failure of commutation. For a tileable rectangle the source sketches a witness concept that forces the required grid, using paths with inverse roles to close its squares.

A further expansion needs the full reduction correctness argument: source-backed prerequisites for how the TBoxes enforce the matching and prescribed-border conditions, how non-expandable models give a finite rectangular grid, and how the witness concept forces that grid in the other direction.

## Sources

- C. Lutz, D. Walther and F. Wolter, “Conservative Extensions in Expressive Description Logics”, *Proceedings of IJCAI 2007*, pp. 453–458, [proceedings PDF](https://www.ijcai.org/Proceedings/07/Papers/071.pdf). §4, Definition 16, the reduction and witness construction, and the remark after Theorem 17, pp. 457–458.
