# Recurring neon tiling of the quadrant is Σ¹₁-complete

Consider the following problem. An instance is a [quadrant tiling instance](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md) $(T, H, V)$, with a start tile $T_0 \in T$ and a subset $N \subseteq T$ of *neon* tiles. The question is whether there is a solution $\tau : \mathbb{N} \times \mathbb{N} \to T$ of $(T, H, V)$ with $\tau(0, 0) = T_0$ and with $\tau(i, i) \in N$ for infinitely many $i \in \mathbb{N}$, so that neon tiles occur at infinitely many positions of the diagonal. Instances are identified with natural numbers through a computable coding. This problem is [$\Sigma^1_1$-complete under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md): it is in $\Sigma^1_1$, a class of the [analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), and every problem in $\Sigma^1_1$ many-one reduces to it.

## Depends on

- [The quadrant tiling problem](../../../../TheoryOfComputation/undecidable-problems/wang-tiles/quadrant-tiling/quadrant-tiling-problem.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)
- [The analytical class Σ¹₁ and Σ¹₁-hardness under many-one reductions](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-class-sigma-1-1.md)

## Proof depends on

- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md)

## Sources

- R. Goldblatt and M. Jackson, "Well-structured program equivalence is highly undecidable", *ACM Transactions on Computational Logic* 13(3), Article 26, 2012, doi:[10.1145/2287718.2287726](https://doi.org/10.1145/2287718.2287726); read as [arXiv:1103.1433v1](https://arxiv.org/abs/1103.1433v1), whose page numbers are used: Section 3, pp. 3–4 (tile sets and their tilings of the quadrant, and Tiling Fact 1 with the source's proof sketch, which reduces to it the question whether some run of a nondeterministic Turing machine from the blank tape comes back to its initial state infinitely often; the source credits the $\Sigma^1_1$-completeness of that question to D. Harel, *Effective transformations on infinite trees with applications to high undecidability, dominoes and fairness*, *Journal of the ACM* 33 (1986), 224–248, p. 233 (not read; unverified)).
