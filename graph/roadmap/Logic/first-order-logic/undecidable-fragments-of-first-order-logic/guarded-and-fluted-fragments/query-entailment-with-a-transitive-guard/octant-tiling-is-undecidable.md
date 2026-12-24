# The infinite octant tiling problem is undecidable

There is no algorithm deciding whether a finite tiling system with horizontal and vertical matching relations covers the infinite octant $\mathbb O_\infty = \{(n, m) \in \mathbb N^2 : m \le n\}$.

**Theorem (Bresolin, Della Monica, Goranko, Montanari and Sciavicco).** The infinite [octant tiling problem](octant-tiling-problem.md) is undecidable: the predicate on codes of finite tiling systems $\mathcal D = (\mathcal T, \mathcal V, \mathcal H)$ asserting that $\mathcal D$ covers $\mathbb O_\infty$ is not [decidable by a multi-stack machine](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

Bresolin et al. (authors' copy, 7 pages, Section 5, proof of Theorem 17, p. 6) reduce tiling the second octant $\mathcal O = \{(i, j) \in \mathbb N^2 : 0 \le i \le j\}$ to tiling the plane: for a finite set of Wang tiles, König's lemma makes four properties equivalent, namely a tiling of $\mathcal O$, tilings of finite squares of every size, a tiling of $\mathbb N \times \mathbb N$ and a tiling of $\mathbb Z \times \mathbb Z$, so the undecidability of plane tiling carries over. For plane tiling they cite E. Börger, E. Grädel and Y. Gurevich, *The Classical Decision Problem*, Springer, 1997 (not read; unverified). Bednarczyk and Kieroński, KR 2025 (Section 5, pp. 96–97) state undecidability for the lower octant $\mathbb O_\infty$ and matching-relation tiling systems $(\mathcal T, \mathcal V, \mathcal H)$, citing Bresolin et al. (2010).

## Depends on

- [The octant tiling problem](octant-tiling-problem.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The tiling problem is undecidable](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/the-tiling-problem-is-undecidable.md)
- [Compactness criterion for Wang tilings](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/exists-valid-iff-squares.md)
- [Restriction of a plane tiling](../../../../../TheoryOfComputation/undecidable-problems/wang-tiles/restrict.md)
- [Mapping reductions are computed by multi-stack machines](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md)
- [Decidability transfers along mapping reductions](../../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- D. Bresolin, D. Della Monica, V. Goranko, A. Montanari and G. Sciavicco, "Metric Propositional Neighborhood Logics: Expressiveness, Decidability, and Undecidability", authors' copy, 7 pages, <https://www.math.unipd.it/~bresolin/papers/ecai2010.pdf>: Section 5, proof of Theorem 17, p. 6; published in *ECAI 2010: 19th European Conference on Artificial Intelligence*, Frontiers in Artificial Intelligence and Applications 215, IOS Press, 2010, pp. 695–700, [doi:10.3233/978-1-60750-606-5-695](https://doi.org/10.3233/978-1-60750-606-5-695) (not read; unverified).
- B. Bednarczyk and E. Kieroński, "Guarded Fragments Meet Dynamic Logic: The Story of Regular Guards", in *Proceedings of the 22nd International Conference on Principles of Knowledge Representation and Reasoning (KR 2025)*, 2025, pp. 89–99, [doi:10.24963/kr.2025/9](https://doi.org/10.24963/kr.2025/9); open-access proceedings PDF at <https://proceedings.kr.org/2025/9/kr2025-0009-bednarczyk-et-al.pdf>: Section 5, pp. 96–97.
