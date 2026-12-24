# Satisfiability of the uniform one-dimensional fragment with counting is undecidable

Adding counting quantifiers to the uniform one-dimensional fragment of first-order logic with equality makes satisfiability $\Pi^0_1$-complete and finite satisfiability $\Sigma^0_1$-complete, under computable many-one reductions, although the fragment without counting is NEXPTIME-complete.

**Setting (Kieroński and Kuusisto).** The *uniform one-dimensional fragment* $\mathrm{UF}_1^{=}$ over a relational vocabulary $\tau$ is the smallest set of formulas containing the unary $\tau$-atoms (atoms with one free variable), the identity atoms $x = y$, $\top$ and $\bot$, closed under $\neg$ and $\wedge$, and under the following quantification rule: for variables $X = \{x_0, \dots, x_k\}$, a finite set $U$ of fragment formulas with free variables in $X$, a set $V \subseteq X$ and a finite set $F$ of $\tau$-atoms whose variables are exactly $V$ (a *$V$-uniform* set), and a Boolean combination $\varphi$ of formulas in $U \cup F$, both $\exists x_1 \cdots \exists x_k\, \varphi$ and $\exists x_0 \cdots \exists x_k\, \varphi$ are in the fragment. Thus every quantifier block leaves at most one variable free (one-dimensionality), and all atoms with two or more variables in a block use the same variables (uniformity). The extension $\mathrm{UFC}_1^{=}$ also allows the counting quantifiers $\exists^{\geq k}$, $\exists^{\leq k}$ and $\exists^{= k}$ in place of $\exists$. The satisfiability problem asks whether a given sentence has a model, and finite satisfiability whether it has a finite model.

**Theorem (Kieroński and Kuusisto).**

1. The satisfiability problem of $\mathrm{UFC}_1^{=}$ is $\Pi^0_1$-complete under computable many-one reductions (Theorem 5.2 of arXiv:1409.0731v1).
2. The finite satisfiability problem of $\mathrm{UFC}_1^{=}$ is $\Sigma^0_1$-complete under computable many-one reductions (Theorem 5.3 of arXiv:1409.0731v1).

In contrast, satisfiability and finite satisfiability of $\mathrm{UF}_1^{=}$ itself are NEXPTIME-complete (Section 3 of the source), as is two-variable logic with counting quantifiers $\mathrm{FOC}^2$, as the source recalls. Dropping uniformity instead, the general one-dimensional fragment already has undecidable satisfiability (Hella and Kuusisto).

## Depends on

- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [The arithmetical class $\Sigma_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-sigma.md)
- [The arithmetical class $\Pi_n$](../../../../TheoryOfComputation/degrees-and-hierarchies/arithmetical-hierarchy/is-pi.md)

## Proof depends on


- [The tiling problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Horizontal and vertical adjacency in a grid encoding](grid-adjacency-interpretation.md)
- [Counting axioms for grid encodings](counting-grid-axioms.md)
- [The quarter-plane grid maps homomorphically into every model of the counting grid axioms](grid-homomorphism-into-counting-model.md)
- [A square torus maps homomorphically into every finite model of the counting grid axioms](torus-homomorphism-into-finite-model.md)

## Expansion

The linked proof dependencies give the interpreted horizontal and vertical relations, the counting sentence $\eta$, and the homomorphisms from the quarter-plane grid into every interpreted model and from some square torus into every finite interpreted model.

The arithmetical upper bounds require the effective translation of counting quantifiers into first-order logic, the enumeration of first-order unsatisfiable sentences for the $\Pi^0_1$ bound, and the enumeration of finite models for the $\Sigma^0_1$ bound.

The reductions also require checking that $\eta$ lies in the counting fragment and has models interpreting the quarter-plane grid and every even-sided square torus. For each finite nonempty tile set, the tile sentence must be expressible in the fragment: it assigns exactly one tile to each element and excludes edge-color mismatches along both interpreted relations. The two reduction equivalences use pullback of tile assignments along the homomorphisms in one direction and the grid and torus realizations in the other, with the passage from an arbitrary square period to an even period in the finite case. Thus quarter-plane tilability must be linked to satisfiability of the combined sentence, and periodic tilability to its finite satisfiability.

The hardness inputs still require pages for the $\Pi^0_1$-completeness of tiling $\mathbb N\times\mathbb N$ and the $\Sigma^0_1$-completeness of periodic tiling. The equivalence of quarter-plane and whole-plane tilability by compactness also remains a separate prerequisite.

## Sources

- E. Kieroński and A. Kuusisto, "Complexity and Expressivity of Uniform One-Dimensional Fragment with Equality", in *Mathematical Foundations of Computer Science 2014 (MFCS 2014), Part I*, Lecture Notes in Computer Science 8634, Springer, 2014, pp. 365–376, doi:[10.1007/978-3-662-44522-8_31](https://doi.org/10.1007/978-3-662-44522-8_31); read as arXiv:1409.0731v1 ([arXiv](https://arxiv.org/abs/1409.0731v1)), whose numbering is used (counters within section): the definition of the fragment in Section 2, the complexity results of Section 3, and Theorems 5.2 and 5.3 of Section 5.
