# Validity in well-structured PDL with the fixed-point test is Π¹₁-hard

Consider [well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md). The page takes the atomic programs to be $a_0, a_1, a_2, \dots$ and the atomic propositions to be $q_0, q_1, q_2, \dots$, indexed by the natural numbers. Each formula has a natural-number code, given by a computable injective map whose set of codes is decidable and whose decoding is computable, and a set $X$ of formulas is *$\Pi^1_1$-hard* when every set $A \subseteq \mathbb{N}$ in the class $\Pi^1_1$ of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md) many-one reduces to it: some computable function $f : \mathbb{N} \to \mathbb{N}$, which need not be injective, has $n \in A$ exactly when $f(n)$ is the code of a formula in $X$, as in [Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md). Then the set of formulas valid over all [PDL models](../propositional-dynamic-logic-pdl/model.md) is $\Pi^1_1$-hard, and so is the set of formulas valid over the PDL models in which every atomic program denotes a partial function.

## Remarks

The source's claims beyond the statement above. The source states the theorem for every variant of PDL in which the Boolean connectives, composition, while loops, the modal operators and $\mathrm{fix}$ can be expressed, whether or not atomic programs are taken to be deterministic (Theorem 4.1, p. 5), and its proof also shows that the satisfiable formulas form a $\Sigma^1_1$-hard set (p. 6).

## Depends on

- [Well-structured PDL with the fixed-point test](well-structured-pdl-with-fix.md)
- [PDL model](../propositional-dynamic-logic-pdl/model.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Recurring neon tiling of the quadrant is Σ¹₁-complete](recurring-neon-tiling-is-sigma-1-1-complete.md)
- [Boxed iteration as a while loop](boxed-iteration-as-a-while-loop.md)

## Expansion

The source's proof (Section 4, pp. 4–6) needs a page for each of these steps:

- a computable map sending each instance of the [recurring neon tiling problem](recurring-neon-tiling-is-sigma-1-1-complete.md), with tiles $0, \dots, k - 1$, to a formula built from one atomic proposition per tile, four atomic programs for the directions of a grid, and the source's propositions $\mathsf{square}$, $\rho_1$, $\rho_2$ and $\rho_3$ (pp. 4–5);
- for each instance, the equivalence of three conditions (pp. 5–6): the instance has a solution with the start tile at the origin and neon tiles at infinitely many diagonal positions; the formula holds at some state of a PDL model in which every atomic program denotes an injective partial function; and the formula holds at some state of some PDL model;
- the passage to validity: a formula is valid over a class of models exactly when its negation holds at no state of any model in the class, so the map sending an instance to the negation of its formula reduces the complement of the recurring neon tiling problem to validity over all PDL models and to validity over those whose atomic programs denote partial functions, and the complement of a $\Sigma^1_1$-complete set is $\Pi^1_1$-complete.

Leads: lemmas of the same shape for other logics, such as [A model of the grid formula gives a tiling of the quadrant](../../epistemic-logic-model-change-and-belief-revision/epistemic-logic/public-announcement-logic/qpalc-satisfiability/model-of-grid-formula-gives-tiling.md) and [A tiling of the quadrant in which the designated tile stays in the first column gives a model of the grid formula](../../epistemic-logic-model-change-and-belief-revision/epistemic-logic/public-announcement-logic/qpalc-satisfiability/tiling-gives-model-of-grid-formula.md).

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 4, pp. 4–6 (the atomic propositions and programs of the encoding, the propositions $\mathsf{square}$, $\rho_1$, $\rho_2$ and $\rho_3$, Theorem 4.1 and its proof).
