# Recurring neon tiling of the quadrant is Σ¹₁-complete

Consider the following problem. An instance is a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(T, H, V)$, with a start tile $T_0 \in T$ and a subset $N \subseteq T$ of *neon* tiles. The question is whether there is a solution $\tau : \mathbb{N} \times \mathbb{N} \to T$ of $(T, H, V)$ with $\tau(0, 0) = T_0$ and with $\tau(i, i) \in N$ for infinitely many $i \in \mathbb{N}$, so that neon tiles occur at infinitely many positions of the diagonal. For the coding, the tiles of an instance are the numbers $0, 1, \dots, k - 1$ for some $k \ge 1$, so that an instance is given by $k$, the relations $H$ and $V$, the start tile $T_0$ and the set $N$; each instance has a natural-number code, given by a computable injective map on these data whose set of codes is decidable and whose decoding is computable. This problem is [$\Sigma^1_1$-complete under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): it is in $\Sigma^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), and every problem in $\Sigma^1_1$ many-one reduces to it, through a computable function on codes that need not be injective.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Expansion

The source's proof sketch of Tiling Fact 1 (pp. 3–4) needs a page for each of these steps:

- the $\Sigma^1_1$-completeness of the question whether a nondeterministic Turing machine, started in its initial state on a blank tape that is infinite in one direction, has a run that returns to its initial state infinitely often, which the source credits to D. Harel, *Journal of the ACM* 33 (1986), 224–248, p. 233 (not read; unverified);
- a computable map from such machines to instances of the problem above, using an encoding of machines by tiles adapted from R. Robinson, *Inventiones Mathematicae* 12 (1971), 177–209 (not read; unverified): the action tiles of a step into the initial state become neon, the other tiles apart from initial and action tiles get neon copies, and the horizontal constraints let neon tiles sit only beside neon tiles, so that the machine has a run returning to its initial state infinitely often exactly when the instance has a solution with the start tile at the origin and neon tiles at infinitely many diagonal positions (p. 4);
- membership of the problem in $\Sigma^1_1$, which the source asserts without detail (p. 4).

Leads: [The recurring tiling problem for the quadrant is Σ¹₁-complete](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/recurring-quadrant-tiling-is-sigma-1-1-complete.md) states a related problem, a designated Wang tile occurring infinitely often in the first column, and lists the same machine problem among the steps of its own Expansion; [Recurring computations of two-counter machines are Σ¹₁-hard](../../../../TheoryOfComputation/equivalence-of-models/counter-machines/recurring-computations-of-two-counter-machines.md) refers to it as well.

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 3, pp. 3–4 (tile sets and their tilings of the quadrant, and Tiling Fact 1 with the source's proof sketch, which reduces to it the question whether a nondeterministic Turing machine, started in its initial state on a blank tape that is infinite in one direction, has a run that comes back to its initial state infinitely often; the source credits the $\Sigma^1_1$-completeness of that question to D. Harel, *Effective transformations on infinite trees with applications to high undecidability, dominoes and fairness*, *Journal of the ACM* 33 (1986), 224–248, p. 233 (not read; unverified)).
