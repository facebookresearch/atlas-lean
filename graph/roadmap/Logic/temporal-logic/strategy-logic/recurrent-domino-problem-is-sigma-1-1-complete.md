# The recurrent domino problem is Σ¹₁-complete

Whether a finite set of tile types tiles the quarter plane with a distinguished tile occurring infinitely often in the first row is complete for the level $\Sigma^1_1$ of the analytical hierarchy (Harel).

An *$\mathbb N \times \mathbb N$ recurrent domino system* $\mathcal D = \langle D, H, V, t_0 \rangle$ consists of a finite nonempty set $D$ of domino types, horizontal and vertical matching relations $H, V \subseteq D \times D$, and a distinguished type $t_0 \in D$. A *solution* is a map $\partial : \mathbb N \times \mathbb N \to D$ such that, for all $x, y \in \mathbb N$, $(\partial(x, y), \partial(x + 1, y)) \in H$, $(\partial(x, y), \partial(x, y + 1)) \in V$, and $\partial(x, 0) = t_0$ for infinitely many $x$. The *recurrent domino problem* asks whether a given system has a solution.

**Theorem (Harel).** The recurrent domino problem is [$\Sigma^1_1$](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)-complete under computable many-one reductions, and in particular undecidable.

## Depends on

- [Analytical hierarchy](../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Membership in $\Sigma^1_1$ follows by coding the tiling as one function $\mathbb N\to\mathbb N$. The finite tile alphabet and adjacency conditions are arithmetical, as is the recurrence condition $\forall m\,\exists x\ge m\;[\partial(x,0)=t_0]$. The hardness argument is cited to Harel. A good expansion separates the source problem about a recurrent computation and its reduction to this exact first-row tiling variant.

## Sources

- F. Mogavero, A. Murano, G. Perelli and M. Y. Vardi, "Reasoning about strategies: on the satisfiability problem", *Logical Methods in Computer Science* 13(1), Paper 9, 2017, doi:10.23638/LMCS-13(1:9)2017; read as arXiv:1611.08541v3, <https://arxiv.org/abs/1611.08541v3>: Section 3.2, Definition 3.6 and the paragraph before it, which recalls Harel's result.
- D. Harel, "A Simple Highly Undecidable Domino Problem", in *Logic and Computation Conference*, 1984, as cited by the first source for this theorem.
- D. Harel, *Recurring dominoes: making the highly undecidable highly understandable*, Annals of Discrete Mathematics 24 (1985), pp. 51–72, for the broader treatment of recurrent tiling.
